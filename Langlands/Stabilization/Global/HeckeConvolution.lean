import Langlands.Stabilization.Global.HeckeShellTypes
import Langlands.Stabilization.Global.HeckeLocalCharacter
import Langlands.Stabilization.Global.HeckeOrigin

/-! # Double cosets acting on level tests and their traces -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Shimura Langlands.Shimura.LevelHecke

namespace Langlands.Stabilization.Global.HeckeConvolution
open Spectral HeckeSpectrum HeckeBiInvariant
universe v w

/-- Left translation by a level element permutes the represented cosets `z K`. -/
theorem fixed_sum {G : Type*} [Group G] {K : Subgroup G} {g : G} {s : Finset G}
    (hs : IsDoubleCosetTransversal K g s) (f : G → ℂ)
    (hf : ∀ k ∈ K, ∀ x, f (k * x) = f x) (k : G) (hk : k ∈ K) (x : G) :
    ∑ z ∈ s, f (z⁻¹ * (k * x)) = ∑ z ∈ s, f (z⁻¹ * x) := by
  have h (a : G) (ha : a ∈ K) (z : G) (hz : z ∈ s) :
      ∃! w, w ∈ s ∧ w⁻¹ * (a * z) ∈ K := by
    obtain ⟨b, hb, c, hc, rfl⟩ := hs.1 z hz
    rw [← mul_assoc, ← mul_assoc]
    exact hs.2 _ (K.mul_mem ha hb) _ hc
  unfold ExistsUnique at h
  choose p hp hu using h
  have hinv (z y : G) (hy : y⁻¹ * (k * z) ∈ K) : z⁻¹ * (k⁻¹ * y) ∈ K := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using K.inv_mem hy
  have hinv' (z y : G) (hy : z⁻¹ * (k⁻¹ * y) ∈ K) : y⁻¹ * (k * z) ∈ K := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using K.inv_mem hy
  symm
  refine Finset.sum_bij' (p k hk) (p k⁻¹ (K.inv_mem hk))
    (fun z hz => (hp k hk z hz).1) (fun z hz => (hp _ (K.inv_mem hk) z hz).1) ?_ ?_ ?_
  · intro z hz
    exact (hu _ (K.inv_mem hk) _ _ z ⟨hz, hinv _ _ (hp k hk z hz).2⟩).symm
  · intro z hz
    exact (hu _ hk _ _ z ⟨hz, hinv' _ _ (hp _ (K.inv_mem hk) z hz).2⟩).symm
  · intro z hz
    simpa only [mul_assoc, mul_inv_cancel_left] using
      (hf _ (hp k hk z hz).2 (z⁻¹ * x)).symm

/-- The outside eigenvalue equation on a prescribed transversal, with no
inner product required on the space of the representation. -/
theorem spherical_of_away {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : Type*} [AddCommGroup H] [Module ℂ H] {A : Subgroup G} {K : CompactOpenLevel A}
    {ρ : Representation ℂ G H} {c : LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] ℂ}
    (hc : HasAwayHeckeCharacter ρ A K c ⊤) :
    ∀ x ∈ A, ∀ s, IsDoubleCosetTransversal (K.subgroup.map A.subtype) x s →
      ∀ v : H, (∀ k ∈ K.subgroup.map A.subtype, ρ k v = v) →
        ∑ z ∈ s, ρ z v = awayHeckeValue A K c x • v := by
  intro x hx s hs v hf
  let g : A := ⟨x, hx⟩
  let w : fixedVectors (ρ.comp A.subtype) K.subgroup :=
    ⟨v, fun k => hf _ (Subgroup.mem_map_of_mem A.subtype k.property)⟩
  have he := congrArg Subtype.val (hc w Submodule.mem_top (doubleCoset K g))
  rw [doubleCoset_smul, heckeOperator_apply_out] at he
  rw [awayHeckeValue, dite_eq_left hx]
  let R (q : HeckeCosets K K g) := A.subtype ((q.out : A) * g)
  let D := K.subgroup.map A.subtype
  have rel (q : HeckeCosets K K g) : ∃! z, z ∈ s ∧ z⁻¹ * R q ∈ D := by
    have h := hs.2 _ (Subgroup.mem_map_of_mem A.subtype q.out.property)
      1 (Subgroup.one_mem _)
    rw [mul_one] at h
    exact h
  unfold ExistsUnique at rel
  choose p hp hu using rel
  have co (q : HeckeCosets K K g) :
      cosetPoint K K g q = (((q.out : A) * g : A) : A ⧸ K.subgroup) :=
    (congrArg (cosetPoint K K g) (QuotientGroup.out_eq' q)).symm
  refine Eq.trans ?_ he
  symm
  change ∑ q : HeckeCosets K K g, ρ (R q) v = _
  refine Finset.sum_bij (fun q _ => p q) (fun q _ => (hp q).1) ?_ ?_ ?_
  · intro q _ r _ eq
    apply cosetPoint_injective K K g
    rw [co, co, QuotientGroup.eq]
    apply (Subgroup.mem_map_iff_mem A.subtype_injective).mp
    have hq := (hp q).2
    rw [eq] at hq
    change (R q)⁻¹ * R r ∈ D
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
      D.mul_mem (D.inv_mem hq) (hp r).2
  · intro z hz
    obtain ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩ := hs.1 _ hz
    let q : HeckeCosets K K g := (⟨k, hk⟩ : K.subgroup)
    refine ⟨q, Finset.mem_univ _, (hu q _ ⟨hz, ?_⟩).symm⟩
    have hm : (k * g)⁻¹ * ((q.out : A) * g) ∈ K.subgroup := QuotientGroup.eq.mp (co q)
    rw [mul_inv_rev, mul_assoc]
    exact D.mul_mem (D.inv_mem (Subgroup.mem_map_of_mem A.subtype hl))
      (Subgroup.mem_map_of_mem A.subtype hm)
  · intro q _
    have h := congrArg (ρ (p q)) (hf _ (hp q).2)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at h
    exact h

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

local notation "A" => AdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G

theorem finite_translate (D : HeckeData F G) (f : D.space) (y : Af) :
    (fun x => f.val (ofFinite F G y * x)) ∈ D.space := by
  obtain ⟨⟨hc, hs, L, hL, hR⟩, ⟨B, hB, hsup⟩, hz, b, hb⟩ := f.property
  let c : Af →* Af := (MulAut.conj y).toMonoidHom
  have hcont : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
  let J := b.level ⊓ OpenSubgroup.comap c hcont b.level
  refine ⟨⟨hc.comp (continuous_const.mul continuous_id), ?_, L, hL, ?_⟩,
    ⟨(fun a => (ofFinite F G y)⁻¹ * a) '' B,
      hB.image (continuous_const.mul continuous_id), ?_⟩, ?_,
    ⟨b.coeff, b.finite, J, inf_le_left.trans b.le⟩, ?_, ?_, ?_, ?_⟩
  · intro a
    have he : functionInfiniteSlice F G (fun x => f.val (ofFinite F G y * x)) a =
        functionInfiniteSlice F G f.val (y * a) := by
      funext r
      simp only [functionInfiniteSlice, ofFinite_eq_pair, pair_mul, one_mul]
    rw [he]
    exact hs _
  · intro k hk x
    simpa only [mul_assoc] using hR k hk (ofFinite F G y * x)
  · intro x hx
    obtain ⟨a, ha, z, he⟩ := hsup _ hx
    exact ⟨_, Set.mem_image_of_mem _ ha, z, by rw [mul_assoc, he, inv_mul_cancel_left]⟩
  · intro x z
    simpa only [mul_assoc] using hz (ofFinite F G y * x) z
  · intro x
    have e (k : D.K) := (factors_commute F G k.val y).inv_left.symm.eq
    simpa only [← mul_assoc, e] using hb.1 (ofFinite F G y * x)
  · intro x
    simpa only [mul_assoc] using hb.2.1 (ofFinite F G y * x)
  · intro k hk x
    have h := hb.2.2.1 (y * k * y⁻¹) hk.2 (ofFinite F G y * x)
    simpa only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using h
  · intro k hk x
    simpa only [mul_assoc] using hb.2.2.2 _ hk.1 (ofFinite F G y * x)

variable {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {V : Finset (FinitePlace F)}

local notation "AX" => AdelicGroupPoints F X.G

omit [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] in
theorem basis_mem (b : X.U.BasisTest V) (f : X.Level V) : b.apply f.val ∈ X.Level V := by
  let s := b.reps.image (ofPlace F X.G (.inr b.v))
  have hs := X.U.transversal_ofPlace b.outside b.transversal
  have he : b.apply f.val = ∑ z ∈ s, fun x => f.val (z⁻¹ * x) := by
    have hinj : Function.Injective (ofPlace F X.G (.inr b.v)) := by
      intro a c h
      simpa only [atPlace_ofPlace_same] using congrArg (atPlace F X.G (.inr b.v)) h
    funext x
    simp only [BasisTest.apply, s, Finset.sum_image hinj.injOn, Finset.sum_apply,
      atOnePlace_eq_ofPlace]
  rw [he]
  constructor
  · apply X.D.space.sum_mem
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    have hi := (ofPlace_mem_away b.outside a).1
    have ht : ofFinite F X.G (finite F X.G (ofPlace F X.G (.inr b.v) a)) =
        ofPlace F X.G (.inr b.v) a := by
      rw [ofFinite_eq_pair, ← hi, pair_projections]
    simpa only [map_inv, ht, includeLevel] using finite_translate X.D (includeLevel f)
      (finite F X.G (ofPlace F X.G (.inr b.v) a))⁻¹
  · intro k hk x
    simp only [Finset.sum_apply]
    refine ⟨fixed_sum hs f.val (fun l hl a => (f.property.2 l hl a).1) k hk x, ?_⟩
    exact Finset.sum_congr rfl fun z _ => by rw [← mul_assoc, (f.property.2 k hk _).2]

variable {T : AdelicTwist F X.G} {K : AdelicLevels F X.G}
  (e : X.D.space → T.Test) (he : ∀ f, (e f).val = f.val)

omit [IsAffineHom X.G.X.hom] in
include he in
theorem left_fixed (hK : K.L = X.U.K) (f : X.Level V) :
    LeftFixed K V (e (includeLevel f)) := by
  intro k hk x
  rw [hK] at hk
  rw [he]
  exact (f.property.2 k hk x).1

variable (π : AdelicOmegaRep.{0,v} T)

omit [IsAffineHom X.G.X.hom] in
include he in
theorem basis_integrated (b : X.U.BasisTest V) (f g : X.Level V)
    (hg : g.val = b.apply f.val) (x : π.V) :
    π.integrated (e (includeLevel g)) x =
      ∑ a ∈ b.reps, π.rho (atOnePlace F X.G b.v a) (π.integrated (e (includeLevel f)) x) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  let φ := e (includeLevel f)
  let w (a : PlaceGroupPoints F X.G (.inr b.v)) (y : AX) :=
    φ.val ((atOnePlace F X.G b.v a)⁻¹ * y) * l (π.rho y x)
  have hw (a) : Integrable (w a) Measure.haar := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (φ.property.1.1.1.comp (continuous_const.mul continuous_id)).mul
        (l.continuous.comp (π.continuous_action.comp (continuous_id.prodMk continuous_const)))
    · exact (φ.property.1.2.1.comp_homeomorph
        (Homeomorph.mulLeft (atOnePlace F X.G b.v a)⁻¹)).mul_right
  rw [map_sum]
  calc
    _ = ∑ a ∈ b.reps, ∫ y : AX, w a y ∂Measure.haar := by
      rw [← integral_finsetSum _ (fun a _ => hw a)]
      unfold AdelicOmegaRep.integrated
      rw [(π.integrals _).choose_spec.2]
      apply integral_congr_ae
      filter_upwards with y
      simp only [w, φ, he, includeLevel, hg, BasisTest.apply, Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl fun _ _ => (HeckeShellTypes.translated_entry π φ x l _).symm

include he in
theorem basis_character (b : X.U.BasisTest V) (f g : X.Level V) (hg : g.val = b.apply f.val)
    {c : K.Character V} {p : X.U.Family V} (hp : AdelicLevels.Realizes c p)
    (hc : π.HasSphericalLabel K V c) :
    π.character (e (includeLevel g)) = b.value p * π.character (e (includeLevel f)) := by
  have hs := spherical_of_away hc.2
  rw [K.away_eq, hp.level] at hs
  have hop (x : π.V) : π.integrated (e (includeLevel g)) x =
      b.value p • π.integrated (e (includeLevel f)) x := by
    have hf := fixed_integrated π _ (left_fixed e he hp.level f) x
    rw [hp.level] at hf
    have h := hs _ (ofPlace_mem_away b.outside b.g) _ (X.U.transversal_ofPlace b.outside b.transversal)
      (π.integrated (e (includeLevel f)) x) hf
    have hinj : Function.Injective (ofPlace F X.G (.inr b.v)) := by
      intro a d h'
      simpa only [atPlace_ofPlace_same] using congrArg (atPlace F X.G (.inr b.v)) h'
    rw [Finset.sum_image hinj.injOn] at h
    rw [basis_integrated e he π b f g hg, BasisTest.value, ← hp.single b.v b.outside b.g]
    simp only [AdelicLevels.localValue, atOnePlace_eq_ofPlace]
    exact h
  have ht : π.twistedOperator (e (includeLevel g)) =
      b.value p • π.twistedOperator (e (includeLevel f)) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact hop (π.twist x.val)
  rw [AdelicOmegaRep.character, ht, map_smul]
  rfl

include he in
theorem word (f : X.Level V) (l : List (X.U.BasisTest V)) :
    ∃ g : X.Level V, g.val = l.foldr BasisTest.apply f.val ∧
      ∀ (π : AdelicOmegaRep.{0,v} T) (c : K.Character V) (p : X.U.Family V),
        AdelicLevels.Realizes c p → π.HasSphericalLabel K V c →
        π.character (e (includeLevel g)) =
          (l.map fun b => b.value p).prod * π.character (e (includeLevel f)) := by
  induction l with
  | nil => exact ⟨f, rfl, by simp⟩
  | cons b l ih =>
    obtain ⟨u, hu, h⟩ := ih
    let g : X.Level V := ⟨_, basis_mem b u⟩
    refine ⟨g, by simp only [g, hu, List.foldr_cons], ?_⟩
    intro π c p hp hc
    rw [basis_character e he π b u g rfl hp hc, h π c p hp hc]
    simp only [List.map_cons, List.prod_cons, mul_assoc]

include he in
theorem character (f : X.Level V) (h : X.U.SphericalTest V) :
    ∃ g : X.Level V, g.val = convolve h f.val ∧
      ∀ (π : AdelicOmegaRep.{0,v} T) (c : K.Character V) (p : X.U.Family V),
        AdelicLevels.Realizes c p → π.HasSphericalLabel K V c →
        π.character (e (includeLevel g)) = transform h p * π.character (e (includeLevel f)) := by
  induction h with
  | nil =>
    refine ⟨0, rfl, fun π c p _ _ => ?_⟩
    have hz := character_smul π (e (includeLevel f)) (e (includeLevel (0 : X.Level V))) 0
      (by rw [he, zero_smul]; rfl)
    simpa only [transform, List.map_nil, List.sum_nil, zero_mul, zero_smul] using hz
  | cons a h ih =>
    obtain ⟨u, hu, hw⟩ := word (K := K) e he f a.2
    obtain ⟨z, hz, hr⟩ := ih
    refine ⟨a.1 • u + z, ?_, fun π c p hp hc => ?_⟩
    · change a.1 • u.val + z.val = _
      rw [hu, hz]
      rfl
    · rw [character_add π (e (includeLevel (a.1 • u))) (e (includeLevel z)) _
        (by rw [he, he, he]; rfl), character_smul π (e (includeLevel u)) _ a.1
        (by rw [he, he]; rfl), hw π c p hp hc, hr π c p hp hc]
      simp only [transform, List.map_cons, List.sum_cons, smul_eq_mul, add_mul, mul_assoc]

end Langlands.Stabilization.Global.HeckeConvolution

namespace Langlands.Stabilization.Global
open Spectral HeckeSpectrum
universe v w

/-- Spherical convolution preserves the level and acts on each partial trace
through the Satake family of its actual character. -/
def HeckeConvolutionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {T : AdelicTwist F X.G} {K : AdelicLevels F X.G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (e : X.D.space → T.Test), (∀ f, (e f).val = f.val) →
    ∀ (S : AdelicSpectrum.{v,w} T K ram I) (d : I → ℂ)
    (V : Finset (FinitePlace F)) (f : X.Level V) (h : X.U.SphericalTest V),
    ∃ g : X.Level V, g.val = convolve h f.val ∧
      ∀ (ν : CanonicalInfinitesimalCharacter F X.G T.smooth) (c : K.Character V)
        (p : X.U.Family V), AdelicLevels.Realizes c p →
        S.trace (S.part d V ν c) (e (includeLevel g)) =
          transform h p * S.trace (S.part d V ν c) (e (includeLevel f))

end Langlands.Stabilization.Global
