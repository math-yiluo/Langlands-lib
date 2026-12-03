import Langlands.Global.AdelicProjectedLeviIwasawaHeight
import Langlands.Global.AdelicRelativeIwasawaHeight
import Langlands.Global.AdelicIntrinsicStandardFamily
import Langlands.GroupScheme.Rational.ArthurRelativeGammaPrime
import Langlands.GroupScheme.Rational.ArthurRelativeCorootVanishing

/-! # The lower norm-one Levi in the relative cutoff coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry Finset
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "pr[" J "]" => levelProjection hG hi ν D (J : Set Roots)

include hν in
theorem relativeWeight_eq_zero_of_mem_lowerCorootSubspace {R P : Set Roots}
    (hRP : R ⊆ P) (hP : P ⊆ Δ) {α : Roots} (hα : α ∈ P \ R)
    {H : V T} (hH : H ∈ corootSubspace D R) : weight hG hi ν D P α H = 0 :=
  weight_eq_zero_of_mem_corootSpan hG hi D hν hRP hP hα.1 hα.2 hH

set_option maxHeartbeats 4500000 in
include hν in
/-- The two relative tests and the `Γ'` coefficient ignore an added
height in the coroot space of the lower Levi. -/
theorem relativeCutoffs_add_lowerCorootSubspace {R P : Finset Roots}
    (hRP : R ⊆ P) (hP : (P : Set Roots) ⊆ Δ) {H' : V T}
    (hH' : H' ∈ corootSubspace D (R : Set Roots)) (H X : V T) :
    tau hG hi ν D (R : Set Roots) (P : Set Roots) (H + H') =
      tau hG hi ν D (R : Set Roots) (P : Set Roots) H ∧
    gammaPrime hG hi ν D R P (H + H') X = gammaPrime hG hi ν D R P H X ∧
    pr[R] (H + H') - pr[P] (H + H') = pr[R] H - pr[P] H := by
  have hRP' : (R : Set Roots) ⊆ (P : Set Roots) := Finset.coe_subset.mpr hRP
  have hsub : D.realCorootsOf (R : Set Roots) ⊆ D.realCorootsOf (P : Set Roots) := by
    rintro _ ⟨β, hβ, rfl⟩
    exact ⟨β, hRP' hβ, rfl⟩
  have hP' : H' ∈ corootSubspace D (P : Set Roots) := (Submodule.span_mono hsub) hH'
  have hR₀ := levelProjection_eq_zero_of_mem_corootSubspace hG hi hν D (hRP'.trans hP) hH'
  have hP₀ := levelProjection_eq_zero_of_mem_corootSubspace hG hi hν D hP hP'
  have htau {S : Set Roots} (hS : S ⊆ Δ) :
      tau hG hi ν D (R : Set Roots) S (H + H') =
        tau hG hi ν D (R : Set Roots) S H := by
    rw [tau_eq hG hi D _ hS (H + H'), tau_eq hG hi D _ hS H, map_add, hR₀, add_zero]
  refine ⟨htau hP, ?_, by rw [map_add, hR₀, add_zero, map_add, hP₀, add_zero]⟩
  unfold gammaPrime
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hSP, hRS⟩ := Finset.mem_filter.mp hS
  have hSP' : (S : Set Roots) ⊆ P := Finset.coe_subset.mpr (Finset.mem_powerset.mp hSP)
  have hW (α : Roots) (hα : α ∈ (P : Set Roots) \ (S : Set Roots)) :
      weight hG hi ν D (P : Set Roots) α (H + H' - X) =
        weight hG hi ν D (P : Set Roots) α (H - X) := by
    rw [map_sub, map_add, relativeWeight_eq_zero_of_mem_lowerCorootSubspace hG hi hν D
      hRP' hP ⟨hα.1, fun h => hα.2 (hRS h)⟩ hH', add_zero, map_sub]
  have hHat : tauHat hG hi ν D (S : Set Roots) (P : Set Roots) (H + H' - X) =
      tauHat hG hi ν D (S : Set Roots) (P : Set Roots) (H - X) := by
    rw [tauHat_eq hG hi D _ hP (H + H' - X), tauHat_eq hG hi D _ hP (H - X)]
    exact if_congr ⟨fun h α hα => hW α hα ▸ h α hα,
      fun h α hα => (hW α hα).symm ▸ h α hα⟩ rfl rfl
  rw [htau (hSP'.trans hP), hHat]

end Langlands.GroupScheme.ArthurRelative

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  AdelicGroupPoints ArthurParabolicSpaces ArthurRelative

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

set_option quotPrecheck false

local notation "Q[" R "]" => (Fam).finsetIndex R
local notation "M[" R "]" => (Fam).M Q[R]
local notation "low[" R "]" => (Fam).intrinsicStandardFamily Q[R]
local notation "L[" P "," R "," h "]" => (Fam).intrinsicStandardIndex Q[P] Q[R] h
local notation "incl[" R "]" => map F (M[R]) G ((Fam).l Q[R] ≫ (Fam).p Q[R])
local notation "H₀" => height hi hK hρ

set_option maxHeartbeats 2300000 in
/-- The relative shell base point made from a lower norm-one Levi element
and the two compact factors has height in the lower coroot space. -/
def RelativeCutoffLowerLeviHeightStatement : Prop :=
  ∀ (R P : Finset Roots), R ⊆ simpleFinset ν hG hi →
  ∀ (hle : Q[R] ≤ Q[P]),
  ∀ (m : normOneSubgroup F ((low[P]).M L[P,R,hle]))
    (k : (Fam).projectedLeviCompact Q[P] K) (g : K),
    H₀ (incl[P] (map F _ _ ((low[P]).l L[P,R,hle] ≫ (low[P]).p L[P,R,hle]) m.val) *
      (incl[P] k.val * g.val)) ∈ corootSubspace D (R : Set Roots)

set_option maxHeartbeats 3500000 in
theorem relativeCutoffLowerLeviHeight :
    RelativeCutoffLowerLeviHeightStatement hG hi hν D hK hρ := by
  intro R P hR hle m k g
  let e := (Fam).intrinsicNestedLeviIso Q[P] Q[R] hle
  let m' := mapNormOne F _ _ e.hom m
  let mP := map F _ _ ((low[P]).l L[P,R,hle] ≫ (low[P]).p L[P,R,hle]) m.val
  have hcomp : incl[R] m'.val = incl[P] mP := by
    dsimp only [m', mP, mapNormOne_val]
    rw [← map_comp_apply_of_hom, ← map_comp_apply_of_hom, (Fam).intrinsicNestedLeviIso_hom_comp Q[P] Q[R] hle]
  have hcompact : H₀ (incl[P] (mP * k.val)) = H₀ (incl[P] mP) := by
    let t := (Fam).torus Q[P]
    let hiL := ((Fam).intrinsicStandardRootData Q[P]).1
    have : Mono t.hom.hom.left := hiL.isSplitSubtorus.mono
    let hr := ArthurTruncation.bijective_restrictToTorus_minimal F (M[P]) T t ν
      ((low[P]).connectedReductive) hiL ((low[P]).generic)
    let hKp := (Fam).projectedLevi_isIwasawaCompact Q[P] hK
    have hk : height hiL hKp hr (mP * k.val) = height hiL hKp hr mP :=
      congrArg (toA0 hiL.isSplitSubtorus.1 hr) (hKp.height_mul_right mP k.property)
    exact ((Fam).height_map_levi_eq_projected Q[P] hK hρ hiL hr (mP * k.val)).trans
      (hk.trans ((Fam).height_map_levi_eq_projected Q[P] hK hρ hiL hr mP).symm)
  have hg (x : Points) : H₀ (x * g.val) = H₀ x := by
    rw [height, hK.height_mul_right x g.property, ← height]
  change H₀ (incl[P] mP * (incl[P] k.val * g.val)) ∈ _
  rw [← mul_assoc, ← map_mul, hg, hcompact, ← hcomp]
  let famD : StandardParabolicFamily F G := { (Fam) with coroots := D }
  have hK' : IsIwasawaCompact (famD.p famD.bot) K := hK.of_range_eq
    ((Standard.isRepresentedBy_parabolicHom i ν ∅).2.trans (famD.isCompatible famD.bot).parabolic_eq.symm)
  have h := famD.minimalHeight_normOneLevi_mem Q[R] hK' m'
  have hroots : (Q[R].val : Set Roots) = (R : Set Roots) := by
    change (R : Set Roots) ∩ Δ = (R : Set Roots)
    exact Set.inter_eq_left.mpr fun _ hr => (mem_simpleFinset hG hi).mp (hR hr)
  change H₀ (incl[R] m'.val) ∈ corootSubspace D Q[R].val at h
  rwa [hroots] at h

end Langlands.Global.ArthurTruncation
