import Langlands.Stabilization.Global.HeckeSupported

/-! # Automorphic occurrence before evaluation on any test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

namespace Langlands.Stabilization.Global.HeckeVectorOccurrence
open Spectral HeckeSpectrum HeckeConstituent
universe v w
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : AdelicTwist F G} {π : AdelicOmegaRep.{0,v} T}
  {V : Finset (FinitePlace F)} {K : AdelicLevels F G}
  {D : HeckeData F G} {O : AutomorphicModel D}

local notation "A" => AdelicGroupPoints F G
local notation "act" => finitePlotSmoothRightAction F G
local notation "Forms" => FinitePlotSmoothRationalFunctions F G

omit [LocallyOfFiniteType G.X.hom] in
theorem compact (K : AdelicLevels F G) (V : Finset (FinitePlace F)) :
    IsCompact (outside (G := G) K.L V : Set A) := by
  rw [← K.away_eq]
  exact (K.away V).isCompact.image continuous_subtype_val

/-- A core vector with strictly positive real matrix coefficient throughout
the compact subgroup. -/
theorem positive (hπ : π.IsIrreducible) (hu : π.UnramifiedOff K V) :
    ∃ (l : StrongDual ℂ π.V) (y : π.V), y ∈ π.core ∧
      ∀ k ∈ outside (G := G) K.L V, 0 < (l (π.rho k y)).re := by
  obtain ⟨x, hx, hfix⟩ := hu
  have hn : ∃ m : StrongDual ℂ π.V, m x ≠ 0 := by
    by_contra! hz
    exact hx ((SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
      fun m => (hz m).trans (map_zero m).symm)
  obtain ⟨m, hm⟩ := hn
  let l := (m x)⁻¹ • m
  have hl : l x = 1 := inv_mul_cancel₀ hm
  let U := {p : A × π.V | 0 < (l (π.rho p.1 p.2)).re}
  have ho : IsOpen U := isOpen_lt continuous_const
    (Complex.continuous_re.comp (l.continuous.comp π.continuous_action))
  have hs : (outside (G := G) K.L V : Set A) ×ˢ ({x} : Set π.V) ⊆ U := by
    rintro ⟨k, y⟩ ⟨hk, hy⟩
    have hy' : y = x := hy
    subst y
    change 0 < (l (π.rho k x)).re
    rw [hfix k hk, hl, Complex.one_re]
    exact zero_lt_one
  obtain ⟨P, Q, _, hQ, hP, hxQ, hPQ⟩ :=
    generalized_tube_lemma (compact K V) isCompact_singleton ho hs
  obtain ⟨y, hy, hyQ⟩ := hπ.1.exists_mem_open hQ ⟨x, hxQ rfl⟩
  exact ⟨l, y, hy, fun k hk => hPQ (show (k, y) ∈ P ×ˢ Q from ⟨hP hk, hyQ⟩)⟩

theorem orbit_finite (K : AdelicLevels F G) (V : Finset (FinitePlace F)) (f : Forms) :
    (Set.range fun k : outside (G := G) K.L V => act k.val f).Finite := by
  let U := outside (G := G) K.L V
  have : CompactSpace U := isCompact_iff_compactSpace.mp (compact K V)
  obtain ⟨L, ho, _, hf⟩ := finitePlotSmooth_hasFiniteLevel F G f
  apply IsLocallyConstant.range_finite
  rw [IsLocallyConstant.iff_eventually_eq]
  intro k
  have hcont : Continuous (fun j : U => finite F G (k.val⁻¹ * j.val)) :=
    (finite F G).continuous.comp (continuous_const.mul continuous_subtype_val)
  have hmem : finite F G (k.val⁻¹ * k.val) ∈ L := by
    rw [inv_mul_cancel, map_one]
    exact L.one_mem
  filter_upwards [(ho.preimage hcont).mem_nhds hmem] with j hj
  let a := k.val⁻¹ * j.val
  have ha : a ∈ U := U.mul_mem (U.inv_mem k.property) j.property
  have he : ofFinite F G (finite F G a) = a := by
    rw [ofFinite_eq_pair, ← ha.1, pair_projections]
  have hfa : act a f = f := by
    apply Subtype.ext
    have h := hf ⟨finite F G a, hj⟩
    change continuousRightAction F G (ofFinite F G (finite F G a)) f.val = f.val at h
    rwa [he] at h
  calc
    _ = act (k.val * a) f := by rw [show k.val * a = j.val from mul_inv_cancel_left _ _]
    _ = act k.val f := by rw [map_mul, Module.End.mul_apply, hfa]

variable {Y Z : Submodule ℂ (FinitePlotSmoothRationalFunctions F G)}

/-- Average in the numerator, using the finite orbit of a smooth lift. -/
theorem lift (hπ : π.IsIrreducible) (hu : π.UnramifiedOff K V)
    (h : O.IsConstituent Y Z) (M : CoreMap π Y Z) :
    ∃ f ∈ Y, f ∉ Z ∧ ∀ k ∈ outside (G := G) K.L V, act k f = f := by
  obtain ⟨l, y, hy, hpos⟩ := positive hπ hu
  obtain ⟨f, hf, hfy⟩ := M.image hy
  let U := outside (G := G) K.L V
  let s := (orbit_finite K V f).toFinset
  have hs (g : Forms) : g ∈ s ↔ ∃ k : U, act k.val f = g := Set.Finite.mem_toFinset _
  have hmem : ∀ g ∈ s, g ∈ Y := by
    intro g hg
    obtain ⟨k, rfl⟩ := (hs g).mp hg
    exact stable h k.property.1 hf
  have hn : s.Nonempty := ⟨_, (hs _).mpr ⟨1, rfl⟩⟩
  have hmul (k : A) (hk : k ∈ U) (g : Forms) (hg : g ∈ s) : act k g ∈ s := by
    obtain ⟨a, rfl⟩ := (hs g).mp hg
    exact (hs _).mpr ⟨⟨k * a.val, U.mul_mem hk a.property⟩, by
      rw [map_mul, Module.End.mul_apply]⟩
  have hsum := Y.sum_mem hmem
  refine ⟨∑ g ∈ s, g, hsum, ?_, ?_⟩
  · intro hz
    have hp : 0 < (l (M.L (∑ g ∈ s, g))).re := by
      rw [map_sum, map_sum, Complex.re_sum]
      apply Finset.sum_pos _ hn
      intro g hg
      obtain ⟨k, rfl⟩ := (hs g).mp hg
      rw [M.equivariant k.val k.property.1 f hf, hfy]
      exact hpos k.val k.property
    rw [(M.kernel _ hsum).mpr hz, map_zero, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  · intro k hk
    rw [map_sum]
    have hcancel (g : Forms) : act k⁻¹ (act k g) = g := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    refine Finset.sum_bij (fun g _ => act k g) (hmul k hk) ?_ ?_ (fun _ _ => rfl)
    · exact fun _ _ _ _ he => Function.LeftInverse.injective hcancel he
    · intro g hg
      refine ⟨act k⁻¹ g, hmul k⁻¹ (U.inv_mem hk) g hg, ?_⟩
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl

local instance formsGroup : AddCommGroup (FinitePlotSmoothRationalFunctions F G) :=
  Module.addCommMonoidToAddCommGroup ℂ

variable {U : HeckeSpectrum F G} {ram : Finset (FinitePlace F)} {I : Type w}
  (S : AdelicSpectrum.{v,w} T K ram I) {i : I} {c : K.Character V} {a : U.Family V}

theorem occurs (h : O.IsConstituent Y Z) (M : CoreMap (S.rep i) Y Z)
    (hr : ram ⊆ V) (hc : (S.rep i).HasSphericalLabel K V c)
    (ha : AdelicLevels.Realizes c a) : a.OccursIn Y Z := by
  obtain ⟨f, hf, hn, hfix⟩ := lift (S.irreducible i) hc.1 h M
  refine ⟨⟨f, hf, hn, fun k hk => ?_⟩, fun p hp => eigen_mod S h M hr hc ha hp⟩
  rw [ha.level] at hfix
  rw [hfix k hk, sub_self]
  exact Z.zero_mem

theorem automorphic {ν : CanonicalInfinitesimalCharacter F G T.smooth} {d : I → ℂ}
    (hO : ∀ j, d j ≠ 0 → FromForms O (S.rep j)) (hr : ram ⊆ V)
    (ha : AdelicLevels.Realizes c a) (hp : S.part d V ν c ≠ 0) : a.Automorphic O := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
  obtain ⟨hd, _, hc⟩ := labels S (show S.part d V ν c j ≠ 0 from hj)
  obtain ⟨Y, Z, h, ⟨M⟩⟩ := hO j hd
  exact ⟨Y, Z, h, occurs S h M hr hc ha⟩

end Langlands.Stabilization.Global.HeckeVectorOccurrence

namespace Langlands.Stabilization.Global
open Spectral Spectral.AdelicTwist.Stability HeckeSpectrum HeckeConstituent
universe v w

/-- Every nonzero coefficient vector determines an automorphic twisted
family even before taking its trace. The family occurs in every chosen
realization of every contributing constituent. -/
def HeckeVectorOccurrenceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    (B : AdelicEndoscopicFamily.{v,w,v,w,0} S) (d : I → ℂ) (O : AutomorphicModel X.D),
    X.TestChart T K → HeckeTransferred.Alignment X B d → B.SpectralIdentity d →
    (∀ i, d i ≠ 0 → FromForms O (S.rep i)) →
    ∀ V, X.V ⊆ V → ∀ (ν : CanonicalInfinitesimalCharacter F X.G T.smooth) (c : K.Character V),
      S.part d V ν c ≠ 0 →
      ∃! a : X.U.Family V, AdelicLevels.Realizes c a ∧ a ∈ X.U.CAutAt O V ∧
        ∀ i, S.part d V ν c i ≠ 0 → ∀ Y Z, O.IsConstituent Y Z →
          CoreMap (S.rep i) Y Z → a.OccursIn Y Z

end Langlands.Stabilization.Global
