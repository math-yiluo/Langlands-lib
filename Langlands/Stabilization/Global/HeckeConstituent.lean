import Langlands.Stabilization.Global.HeckeConvolution
import Langlands.Stabilization.Global.HeckeVisibility
import Langlands.Stabilization.Global.HeckeAutomorphic

/-! # One-place eigenvalues on an automorphic constituent -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace
open Langlands.Shimura Langlands.Shimura.LevelHecke

namespace Langlands.Stabilization.Global.HeckeConstituent
open Spectral HeckeSpectrum HeckeBiInvariant
universe v w
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {U : HeckeSpectrum F G} {K : AdelicLevels F G} {T : AdelicTwist F G}
  {V : Finset (FinitePlace F)} {p : FinitePlace F} {π : AdelicOmegaRep.{0,v} T}
  {c : K.Character V}
local notation "A" => AdelicGroupPoints F G
local notation "Ap" => PlaceGroupPoints F G (Sum.inr p)
local notation "ins" => ofPlace F G (Sum.inr p)
local notation "Forms" => FinitePlotSmoothRationalFunctions F G
local notation "act" => finitePlotSmoothRightAction F G

theorem local_sum (hK : K.L = U.K) (hc : π.HasSphericalLabel K V c)
    (hp : p ∉ V) {g : Ap} {s : Finset Ap}
    (ht : IsDoubleCosetTransversal (U.K p).toSubgroup g s)
    (x : π.V) (hx : ∀ k ∈ outside (G := G) U.K V, π.rho k x = x) :
    ∑ z ∈ s, π.rho (ins z) x = AdelicLevels.localValue c p g • x := by
  have h := HeckeConvolution.spherical_of_away hc.2
  rw [K.away_eq, hK] at h
  have e := h _ (ofPlace_mem_away hp g) _ (U.transversal_ofPlace hp ht) x hx
  have hi : Function.Injective ins := by
    intro a b he
    simpa only [atPlace_ofPlace_same] using congrArg (atPlace F G (.inr p)) he
  rw [Finset.sum_image hi.injOn] at e
  rw [AdelicLevels.localValue, atOnePlace_eq_ofPlace]
  exact e

/-- A smooth vector fixed at `p` is fixed outside a sufficiently large set
that still omits `p`. -/
theorem omit_place (hp : p ∉ V) (y : π.V)
    (hy : ∀ k ∈ U.K p, π.rho (ins k) y = y)
    (W : Finset (FinitePlace F)) (hW : ∀ k ∈ outside (G := G) U.K W, π.rho k y = y) :
    ∃ B : Finset (FinitePlace F), V ⊆ B ∧ p ∉ B ∧
      ∀ k ∈ outside (G := G) U.K B, π.rho k y = y := by
  let B := (V ∪ W).erase p
  have hp' : p ∉ B := Finset.notMem_erase _ _
  refine ⟨B, fun q hq => Finset.mem_erase.mpr
    ⟨ne_of_mem_of_not_mem hq hp, Finset.mem_union_left _ hq⟩, hp', ?_⟩
  intro k hk
  let z := atPlace F G (.inr p) k
  have hz : z ∈ U.K p := hk.2.2 p hp'
  have ha := (outside (G := G) U.K B).mul_mem
    ((outside (G := G) U.K B).inv_mem (U.ofPlace_mem_outside hp' hz)) hk
  have hr : (ins z)⁻¹ * k ∈ outside (G := G) U.K W := by
    refine ⟨ha.1, fun q hq => ?_, fun q _ => ?_⟩
    · by_cases he : q = p
      · subst q
        rw [map_mul, map_inv, atPlace_ofPlace_same]
        exact inv_mul_cancel _
      · exact ha.2.1 q (Finset.mem_erase.mpr ⟨he, Finset.mem_union_right _ hq⟩)
    · by_cases he : q ∈ B
      · rw [ha.2.1 q he]
        exact (U.K q).one_mem
      · exact ha.2.2 q he
  calc
    _ = π.rho (ins z) (π.rho ((ins z)⁻¹ * k) y) := by
      change _ = (π.rho (ins z) * π.rho ((ins z)⁻¹ * k)) y
      rw [← map_mul, mul_inv_cancel_left]
    _ = y := by rw [hW _ hr, hy _ hz]

variable {ram : Finset (FinitePlace F)} {I : Type w} (S : AdelicSpectrum.{v,w} T K ram I)
  {i : I}

/-- The scalar on a simultaneous fixed vector also works on every smooth
vector fixed by the compact subgroup at just this place. -/
theorem smooth_sum (hK : K.L = U.K) (hr : ram ⊆ V) (hc : (S.rep i).HasSphericalLabel K V c)
    (hp : p ∉ V) {g : Ap} {s : Finset Ap}
    (ht : IsDoubleCosetTransversal (U.K p).toSubgroup g s)
    (y : (S.rep i).V) (hy : ∀ k ∈ U.K p, (S.rep i).rho (ins k) y = y)
    (W : Finset (FinitePlace F))
    (hW : ∀ k ∈ outside (G := G) U.K W, (S.rep i).rho k y = y) :
    ∑ z ∈ s, (S.rep i).rho (ins z) y = AdelicLevels.localValue c p g • y := by
  obtain ⟨B, hB, hp', hfix⟩ := omit_place (π := S.rep i) (U := U) hp y hy W hW
  obtain ⟨x, hx, hf⟩ := hc.1
  rw [hK] at hf
  have hf' (k) (hk : k ∈ outside (G := G) U.K B) := hf k (outside_antitone U.K hB hk)
  obtain ⟨b, hb⟩ := S.spherical i B (hr.trans hB) ⟨x, hx, by rw [hK]; exact hf'⟩
  have he := smul_left_injective ℂ hx
    ((local_sum hK hc hp ht x hf).symm.trans (local_sum hK hb hp' ht x hf'))
  rw [he]
  exact local_sum hK hb hp' ht y hfix

theorem smooth_level (K : AdelicLevels F G) (f : Forms) :
    ∃ W, ∀ k ∈ outside (G := G) K.L W, act k f = f := by
  obtain ⟨L, ho, _, hf⟩ := finitePlotSmooth_hasFiniteLevel F G f
  have hc : IsCompact (outside (G := G) K.L ∅ : Set A) := by
    rw [← K.away_eq]
    exact (K.away ∅).isCompact.image continuous_subtype_val
  obtain ⟨W, hw⟩ := (eventually_outside_subset K.L hc (ho.preimage (finite F G).continuous)
    (show finite F G 1 ∈ L by rw [map_one]; exact L.one_mem)).exists
  refine ⟨W, fun k hk => ?_⟩
  have he : ofFinite F G (finite F G k) = k := by
    rw [ofFinite_eq_pair, ← hk.1, pair_projections]
  apply Subtype.ext
  have h := hf ⟨finite F G k, hw hk⟩
  change continuousRightAction F G (ofFinite F G (finite F G k)) f.val = f.val at h
  rw [he] at h
  exact h

local instance formsGroup : AddCommGroup (FinitePlotSmoothRationalFunctions F G) :=
  Module.addCommMonoidToAddCommGroup ℂ

variable {D : HeckeData F G} {O : AutomorphicModel D}

/-- The finite action on a subquotient of the automorphic forms maps into
the representation, and its image contains the space generated by tests.
Only the restriction of `L` to `Y` is used. -/
structure CoreMap (π : AdelicOmegaRep.{0,v} T) (Y Z : Submodule ℂ Forms) where
  L : Forms →ₗ[ℂ] π.V
  kernel : ∀ f ∈ Y, L f = 0 ↔ f ∈ Z
  image : π.core ≤ Y.map L
  equivariant : ∀ k : A, infinite F G k = 1 → ∀ f ∈ Y, L (act k f) = π.rho k (L f)

def FromForms (O : AutomorphicModel D) (π : AdelicOmegaRep.{0,v} T) : Prop :=
  ∃ Y Z, O.IsConstituent Y Z ∧ Nonempty (CoreMap π Y Z)

variable {Y Z : Submodule ℂ (FinitePlotSmoothRationalFunctions F G)}

omit [LocallyOfFiniteType G.X.hom] in
theorem stable (h : O.IsConstituent Y Z) {k : A} (hk : infinite F G k = 1)
    {f : Forms} (hf : f ∈ Y) : act k f ∈ Y := by
  have he : ofFinite F G (finite F G k) = k := by rw [ofFinite_eq_pair, ← hk, pair_projections]
  have hm : act (ofFinite F G (finite F G k)) f ∈ Y := h.2.2.1.1 _ f hf
  rwa [he] at hm

theorem fixed_iff (h : O.IsConstituent Y Z) (M : CoreMap π Y Z)
    {k : A} (hk : infinite F G k = 1) {f : Forms} (hf : f ∈ Y) :
    act k f - f ∈ Z ↔ π.rho k (M.L f) = M.L f := by
  rw [← M.kernel _ (Y.sub_mem (stable h hk hf) hf), map_sub, M.equivariant k hk f hf,
    sub_eq_zero]

/-- A nonzero trace detects a nonzero fixed vector in the test-generated
space, so the vector can be lifted through the subquotient. -/
theorem simultaneous [IsAffineHom G.X.hom] (hK : K.L = U.K) (h : O.IsConstituent Y Z)
    (M : CoreMap π Y Z) {φ : T.Test} (hφ : LeftFixed K V φ) (hne : π.character φ ≠ 0) :
    ∃ f ∈ Y, f ∉ Z ∧ U.FixedMod V Z f := by
  have he : ∃ x : π.V, π.integrated φ x ≠ 0 := by
    by_contra! hz
    have hop : π.twistedOperator φ = 0 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact hz (π.twist x.val)
    exact hne (by rw [AdelicOmegaRep.character, hop, map_zero])
  obtain ⟨x, hx⟩ := he
  obtain ⟨f, hf, hf'⟩ := M.image (show π.integrated φ x ∈ π.core from (π.intoCore φ x).property)
  refine ⟨f, hf, fun hz => hx (hf'.symm.trans ((M.kernel f hf).mpr hz)), fun k hk => ?_⟩
  rw [fixed_iff h M hk.1 hf, hf']
  exact fixed_integrated π φ hφ x k (by rwa [hK])

theorem eigen_mod (h : O.IsConstituent Y Z) (M : CoreMap (S.rep i) Y Z)
    (hr : ram ⊆ V) (hc : (S.rep i).HasSphericalLabel K V c)
    {a : U.Family V} (ha : AdelicLevels.Realizes c a)
    (hp : p ∉ V) (f : Forms) (hf : f ∈ Y)
    (hy : ∀ k ∈ U.K p, act (atOnePlace F G p k) f - f ∈ Z)
    (g : Ap) (s : Finset Ap) (ht : IsDoubleCosetTransversal (U.K p).toSubgroup g s) :
    (∑ z ∈ s, act (atOnePlace F G p z) f) - U.eval p (a.value p hp) g • f ∈ Z := by
  simp only [atOnePlace_eq_ofPlace] at hy ⊢
  have hfin (k : Ap) : infinite F G (ins k) = 1 := (ofPlace_mem_away hp k).1
  have hfix (k) (hk : k ∈ U.K p) :=
    (fixed_iff h M (hfin k) hf).mp (hy k hk)
  obtain ⟨W, hw⟩ := smooth_level K f
  rw [ha.level] at hw
  have hW (k) (hk : k ∈ outside (G := G) U.K W) : (S.rep i).rho k (M.L f) = M.L f := by
    rw [← M.equivariant k hk.1 f hf, hw k hk]
  have hm : (∑ z ∈ s, act (ins z) f) ∈ Y :=
    Y.sum_mem fun z _ => stable h (hfin z) hf
  rw [← M.kernel _ (Y.sub_mem hm (Y.smul_mem _ hf)), map_sub, sub_eq_zero, map_sum,
    map_smul, ← ha.single p hp g, ← smooth_sum S ha.level hr hc hp ht (M.L f) hfix W hW]
  exact Finset.sum_congr rfl fun z _ => M.equivariant _ (hfin z) f hf

theorem labels {ν : CanonicalInfinitesimalCharacter F G T.smooth} {d : I → ℂ}
    (hi : S.part d V ν c i ≠ 0) :
    d i ≠ 0 ∧ S.infinitesimal i = ν ∧ (S.rep i).HasSphericalLabel K V c := by
  contrapose! hi
  by_cases hd : d i = 0
  · simp [AdelicSpectrum.part, AdelicSpectrum.infinitesimalPart, Set.indicator, hd]
  by_cases hν : S.infinitesimal i = ν
  · exact Set.indicator_of_notMem
      (show i ∉ {j | (S.rep j).HasSphericalLabel K V c} from hi hd hν) _
  · simp [AdelicSpectrum.part, AdelicSpectrum.infinitesimalPart, Set.indicator, hν]

end Langlands.Stabilization.Global.HeckeConstituent

namespace Langlands.Stabilization.Global
open Spectral HeckeConstituent
universe v w

/-- Support of a nonzero pair trace on a left invariant test, assuming a
finite action realization of the contributing representations. -/
def HeckeConstituentStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} (S : AdelicSpectrum.{v,w} T K ram I) (d : I → ℂ)
    (O : AutomorphicModel X.D),
    (∀ i, d i ≠ 0 → FromForms O (S.rep i)) →
    ∀ V, ram ⊆ V → ∀ (ν : CanonicalInfinitesimalCharacter F X.G T.smooth)
      (c : K.Character V) (a : X.U.Family V) (φ : T.Test),
      AdelicLevels.Realizes c a → HeckeBiInvariant.LeftFixed K V φ →
      S.trace (S.part d V ν c) φ ≠ 0 →
      a.Automorphic O ∧ ∃ i, d i ≠ 0 ∧ S.infinitesimal i = ν ∧
        (S.rep i).HasSphericalLabel K V c ∧ (S.rep i).character φ ≠ 0

end Langlands.Stabilization.Global
