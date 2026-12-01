import Langlands.AlgebraicGeometry.AffineCechDeRhamRegluedPullback
import Langlands.AlgebraicGeometry.AffineCechDeRhamClosedBasisSpan

/-! # The closed forms of a lifted Hodge summand on the reglued scheme -/

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_apply inter_le_comp)
open Langlands.Scheme
open scoped Pointwise

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms

variable {R : Type u} [CommRing R]

private lemma mapOne_inverse {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : B ≃ₐ[R] A) (ω : Ω[A⁄R]) :
    mapOne e.toAlgHom (mapOne e.symm.toAlgHom ω) = ω := by
  rw [← mapOne_comp, e.comp_symm, mapOne_id]

section PullBasis

variable {A B κ : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (e : B ≃ₐ[R] A) (b : Module.Basis κ A Ω[A⁄R])

private def pullBasis : Module.Basis κ B Ω[B⁄R] := by
  letI : Module B Ω[A⁄R] := Module.compHom Ω[A⁄R] e.toRingHom
  let b₀ : Module.Basis κ B Ω[A⁄R] := b.mapCoeffs e.symm.toRingEquiv (fun a w => by
    change e (e.symm a) • w = a • w
    rw [e.apply_symm_apply])
  let F : Ω[A⁄R] ≃ₗ[B] Ω[B⁄R] :=
    { toFun := mapOne e.symm.toAlgHom
      invFun := mapOne e.toAlgHom
      left_inv := mapOne_inverse e
      right_inv := mapOne_inverse e.symm
      map_add' := (mapOne e.symm.toAlgHom).map_add
      map_smul' := fun c w => by
        change mapOne e.symm.toAlgHom (e c • w) = c • mapOne e.symm.toAlgHom w
        rw [(mapOne e.symm.toAlgHom).map_smulₛₗ]
        exact congrArg (· • mapOne e.symm.toAlgHom w) (e.symm_apply_apply c) }
  exact b₀.map F

private lemma pullBasis_apply (k : κ) : pullBasis e b k = mapOne e.symm.toAlgHom (b k) := by
  let : Module B Ω[A⁄R] := Module.compHom Ω[A⁄R] e.toRingHom
  rw [pullBasis, Module.Basis.map_apply, Module.Basis.mapCoeffs_apply]
  rfl

end PullBasis

namespace HodgeSummandCocycles

variable {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} [Smooth f] [IsSeparated f] [Finite U.I₀]
  {κ : Type u} [Fintype κ] {I : Ideal R} {b : κ → closedForms f U} {M : Submodule R (H1 f U)}
  (G : HodgeSummandCocycles I b M)
  (E : SheafOfModules.free (R := X.ringCatSheaf) κ ≅ relativeDifferentials f) (hI : I * I = ⊥)

set_option quotPrecheck false in
local notation "regluedF" => G.regluedMap E hI
set_option quotPrecheck false in
local notation "regluedU" => G.regluedCover E hI
set_option quotPrecheck false in
local notation "pullbacks" => G.regluedLocalPullbacks E hI
set_option quotPrecheck false in
local notation "chartIndex" => G.regluedIndex E hI

private abbrev regluedRingEquiv {p : ℕ} (τ : Fin (p + 1) → U.I₀) (i : Fin (p + 1)) :
    tupleSections regluedF regluedU (chartIndex ∘ τ) ≃ₐ[R] tupleSections f U τ :=
  AlgEquiv.ofBijective (f := (pullbacks).sections τ i)
    (G.regluedLocalPullbacks_sections_bijective E hI τ i)

/-- Inverse affine pullback of the local form component of each representative. -/
def regluedFormCochain (k : κ) : Cochains regluedU (oneForms regluedF) 0 := fun σ =>
  mapOne (G.regluedRingEquiv E hI σ 0).symm.toAlgHom ((G.representative k).val.2 σ)

lemma regluedFormCochain_pullback (k : κ) (σ : Fin 1 → U.I₀) :
    mapOne ((pullbacks).sections σ 0) (G.regluedFormCochain E hI k σ) =
      (G.representative k).val.2 σ :=
  mapOne_inverse (G.regluedRingEquiv E hI σ 0) _

private lemma regluedFormCochain_restrict_pullback (k : κ)
    {p : ℕ} (τ : Fin (p + 1) → U.I₀) (i : Fin (p + 1)) :
    mapOne ((pullbacks).sections τ i)
        (restrictCochain (oneForms regluedF) (G.regluedFormCochain E hI k) τ (fun _ => i)) =
      restrictCochain (oneForms f) (G.representative k).val.2 τ (fun _ => i) := by
  let θ : Fin 1 → Fin (p + 1) := fun _ => i
  let σ := τ ∘ θ
  let r := restrictSections regluedF regluedU (chartIndex ∘ τ) θ
  let ω := G.regluedFormCochain E hI k (chartIndex ∘ σ)
  change mapOne ((pullbacks).sections τ i)
    (mapOne r ω) =
    mapOne (restrictSections f U τ θ) ((G.representative k).val.2 σ)
  have hs : (restrictSections f U τ θ).comp ((pullbacks).sections σ 0) =
      ((pullbacks).sections τ i).comp r := (pullbacks).restrict_sections τ θ 0
  rw [← mapOne_comp r ((pullbacks).sections τ i) ω, ← hs, mapOne_comp]
  exact congrArg (mapOne (restrictSections f U τ θ)) (G.regluedFormCochain_pullback E hI k σ)

variable (hframe : ∀ (k : κ) (σ : Fin 1 → U.I₀),
  (b k).val σ = hodgeOneBasis f E _ (isAffineOpen_inter f U σ) k)

include hframe in
private lemma regluedFormCochain_agree (k : κ) (τ : Fin 2 → U.I₀) :
    restrictCochain (oneForms regluedF) (G.regluedFormCochain E hI k) τ (fun _ => 0) =
      restrictCochain (oneForms regluedF) (G.regluedFormCochain E hI k) τ (fun _ => 1) := by
  let e := G.regluedRingEquiv E hI τ (1 : Fin 2)
  let ω₀ : Ω[(tupleSections regluedF regluedU (chartIndex ∘ τ))⁄R] :=
    restrictCochain (oneForms regluedF) (G.regluedFormCochain E hI k) τ (fun _ => 0)
  let ω₁ : Ω[(tupleSections regluedF regluedU (chartIndex ∘ τ))⁄R] :=
    restrictCochain (oneForms regluedF) (G.regluedFormCochain E hI k) τ (fun _ => 1)
  have heq : mapOne e.toAlgHom ω₀ = mapOne e.toAlgHom ω₁ := by
    change mapOne ((pullbacks).sections τ 1) ω₀ = mapOne ((pullbacks).sections τ 1) ω₁
    rw [show mapOne ((pullbacks).sections τ 1) ω₁ =
      restrictCochain (oneForms f) (G.representative k).val.2 τ (fun _ => 1) from
      G.regluedFormCochain_restrict_pullback E hI k τ 1]
    rw [G.regluedLocalPullbacks_sections_transition E hI τ 0 1, mapOne_comp]
    rw [show mapOne ((pullbacks).sections τ 0) ω₀ =
      restrictCochain (oneForms f) (G.representative k).val.2 τ (fun _ => 0) from
      G.regluedFormCochain_restrict_pullback E hI k τ 0]
    exact G.transition_representative_forms E hI hframe k τ
  exact ((mapOne_inverse e.symm ω₀).symm.trans
    (congrArg (mapOne e.symm.toAlgHom) heq)).trans (mapOne_inverse e.symm ω₁)

include hframe in
/-- The form cochain gives a compatible family of closed forms on the reglued scheme. -/
def regluedClosedForm (k : κ) : closedForms regluedF regluedU :=
  ⟨G.regluedFormCochain E hI k, by
    constructor
    · funext τ
      rw [cechD_zero_eq_sub_restrict, ← G.regluedFormCochain_agree E hI hframe k τ, sub_self]
      rfl
    · funext σ
      let σ₀ : Fin 1 → U.I₀ := σ
      let e := G.regluedRingEquiv E hI σ₀ (0 : Fin 1)
      have hd := dOne_natural e.symm.toAlgHom ((G.representative k).val.2 σ₀)
      rw [G.representative_closed k σ₀, map_zero] at hd
      exact hd⟩

include hframe in
private def representativeBasis {p : ℕ} (τ : Fin (p + 1) → U.I₀) :
    Module.Basis κ (tupleSections f U τ) Ω[(tupleSections f U τ)⁄R] := by
  let A := tupleSections f U τ
  let hW := isAffineOpen_inter f U τ
  let b₀ := hodgeOneBasis f E _ hW
  let J := I.map (algebraMap R A)
  have hJ : J * J = ⊥ := by dsimp only [J]; rw [← Ideal.map_mul, hI, Ideal.map_bot]
  let θ : Fin 1 → Fin (p + 1) := fun _ => 0
  let σ := τ ∘ θ
  let w (k : κ) : Ω[A⁄R] := restrictCochain (oneForms f) (G.representative k).val.2 τ θ
  refine basisOfCongruentVectors J hJ b₀ w ?_
  intro k
  change w k - b₀ k ∈ (J • (⊤ : Submodule A Ω[A⁄R])).restrictScalars R
  dsimp only [J]
  rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  let d := inter_le_comp (U := coverOpens U) τ θ
  let ρ : Ω[(tupleSections f U σ)⁄R] →ₗ[R] Ω[A⁄R] := ((oneForms f).map (homOfLE d).op).hom
  have hd : ρ ((b k).val σ) = b₀ k := by
    rw [hframe]
    exact hodgeOneBasis_restrict f E (isAffineOpen_inter f U σ) hW d k
  change ρ ((G.representative k).val.2 σ) - b₀ k ∈ I • (⊤ : Submodule R Ω[A⁄R])
  rw [← hd, ← map_sub]
  exact Submodule.smul_top_le_comap_smul_top I ρ (G.representative_form_sub_mem k σ)

include hframe in
private lemma representativeBasis_apply {p : ℕ} (τ : Fin (p + 1) → U.I₀) (k : κ) :
    G.representativeBasis E hI hframe τ k =
      restrictCochain (oneForms f) (G.representative k).val.2 τ (fun _ => 0) := by
  unfold representativeBasis
  exact basisOfCongruentVectors_apply _ _ _ _ _ k

set_option maxRecDepth 2000 in
include hframe in
/-- The compatible closed forms are bases on the affine tuple intersections. -/
def regluedClosedFormBasis : ClosedFormBasis regluedF regluedU κ where
  forms := G.regluedClosedForm E hI hframe
  basis τ := pullBasis (G.regluedRingEquiv E hI τ 0) (G.representativeBasis E hI hframe τ)
  basis_apply {p} τ i k := by
    let τ₀ : Fin (p + 1) → U.I₀ := τ
    let e := G.regluedRingEquiv E hI τ₀ 0
    let w := G.regluedFormCochain E hI k
    let P := (oneForms regluedF) ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
    have he : pullBasis e (G.representativeBasis E hI hframe τ₀) k =
        restrictCochain (oneForms regluedF) w (chartIndex ∘ τ₀) (fun _ => 0) := by
      rw [pullBasis_apply, G.representativeBasis_apply]
      have h := G.regluedFormCochain_restrict_pullback E hI k τ₀ 0
      let t := restrictCochain (oneForms regluedF) w (chartIndex ∘ τ₀) (fun _ => 0)
      exact (congrArg (mapOne e.symm.toAlgHom) h.symm).trans (mapOne_inverse e.symm t)
    have hw : Langlands.Cohomology.Cech.d P (coverOpens regluedU) 0 w = 0 :=
      (G.regluedClosedForm E hI hframe k).property.1
    have hres : restrictCochain (oneForms regluedF) w τ (fun _ => 0) =
        restrictCochain (oneForms regluedF) w τ (fun _ => i) :=
      Langlands.Cohomology.AbelianSheafCechH1.zeroCocycle_compatible
        (P := P) (U := coverOpens regluedU) (z := w) hw (τ 0) (τ i)
        (inter_le_comp (U := coverOpens regluedU) τ (fun _ : Fin 1 => 0))
        (inter_le_comp (U := coverOpens regluedU) τ (fun _ : Fin 1 => i))
    exact he.trans hres

include hframe in
private lemma regluedForm_overlap_contraction (k : κ) (τ : Fin 2 → U.I₀) :
    (pullbacks).contraction hI τ 1 0
      (restrictCochain (oneForms regluedF) (G.regluedFormCochain E hI k) τ (fun _ => 1)) =
      (G.representative k).val.1 τ := by
  let L := pullbacks
  let A := tupleSections f U τ
  let B := tupleSections regluedF regluedU (chartIndex ∘ τ)
  let hW := isAffineOpen_inter f U τ
  let s : B →ₐ[R] A := L.sections τ 0
  let C := G.overlapContraction E hW (inter_le_apply τ 0) (inter_le_apply τ 1)
  let hC := G.overlapContraction_mem E hW (inter_le_apply τ 0) (inter_le_apply τ 1)
  let a := addDerivation I hI C hC
  let t := AlgHom.id R A
  let hc := addDerivation_sub_mem I hI C hC
  let ω : Ω[B⁄R] := restrictCochain (oneForms regluedF)
    (G.regluedFormCochain E hI k) τ (fun _ => 0)
  have he₁ : L.sections τ 1 = a.comp s := G.regluedLocalPullbacks_sections_transition E hI τ 0 1
  have he₀ : L.sections τ 0 = t.comp s := (AlgHom.id_comp s).symm
  have hcs (x : B) : a.comp s x - t.comp s x ∈ I.map (algebraMap R A) := hc (s x)
  rw [← G.regluedFormCochain_agree E hI hframe k τ]
  change contractDifferenceOne (L.sections τ 1) (L.sections τ 0) hI (L.congruent τ 1 0) ω = _
  calc
    _ = contractDifferenceOne (a.comp s) (t.comp s) hI hcs ω :=
      contractDifferenceOne_congr _ _ hI _ _ _ hcs he₁ he₀ ω
    _ = contractDifferenceOne a t hI hc (mapOne s ω) :=
      contractDifferenceOne_precomp a t hI hc s hcs ω
    _ = C (mapOne s ω) := contractDifferenceOne_addDerivation I hI C hC _
    _ = _ := by
      have h := G.regluedFormCochain_restrict_pullback E hI k τ 0
      exact (congrArg C h).trans (G.overlapContraction_representative E hI hframe k τ 0)

variable [IsProper (pullback.snd f (quotientBaseMap I))]

local instance : Smooth regluedF := G.smooth_regluedMap E hI
local instance : IsProper regluedF := G.proper_regluedMap E hI

/-- The corrected pullback of each closed form recovers its chosen cocycle class. -/
theorem pullbackH1_regluedClosedForm (k : κ) :
    (pullbacks).pullbackH1 hI
      (closedFormClass regluedF regluedU (G.regluedClosedForm E hI hframe k)) =
      (boundaries f U).mkQ (G.representative k) := by
  let ω := G.regluedClosedForm E hI hframe k
  let z : cocycles regluedF regluedU := ⟨(0, ω.val), by
    have hw := ω.property
    change cechD regluedU (oneForms regluedF) 0 ω.val = 0 ∧
      cochainMap regluedU (exteriorD1 regluedF) 0 ω.val = 0 at hw
    change D1 regluedF regluedU (0, ω.val) = 0
    rw [D1_apply, map_zero, map_zero, sub_zero, hw.1, hw.2]
    rfl⟩
  change (pullbacks).pullbackH1 hI ((boundaries regluedF regluedU).mkQ z) = _
  rw [LocalPullbacks.pullbackH1_mk]
  apply congrArg ((boundaries f U).mkQ)
  apply Subtype.ext
  refine Prod.ext (funext fun τ => ?_) (funext fun σ => ?_)
  · change ((pullbacks).cochainOne hI z.val).1 τ = _
    rw [LocalPullbacks.cochainOne_fst]
    change (pullbacks).sections τ 0 0 + (pullbacks).contraction hI τ 1 0
      (restrictCochain (oneForms regluedF) (G.regluedFormCochain E hI k) τ (fun _ => 1)) = _
    rw [map_zero, zero_add]
    exact G.regluedForm_overlap_contraction E hI hframe k τ
  · exact G.regluedFormCochain_pullback E hI k σ

include hframe in
/-- With constant global functions on the reglued scheme, the marked
pullback carries its Hodge step onto the supplied summand. -/
theorem map_hodgeF1_reglued (hconst : Function.Surjective (regluedF).appTop.hom) :
    (hodgeF1 regluedF regluedU).map ((pullbacks).pullbackH1 hI) = M := by
  let B := G.regluedClosedFormBasis E hI hframe
  rw [← B.span_hodgeF1 hconst, Submodule.map_span, ← Set.range_comp]
  change Submodule.span R (Set.range fun k => (pullbacks).pullbackH1 hI
      (closedFormClass regluedF regluedU (G.regluedClosedForm E hI hframe k))) = M
  simp only [G.pullbackH1_regluedClosedForm E hI hframe]
  exact G.span_representative

end HodgeSummandCocycles

end Langlands.AlgebraicGeometry.AffineCechDeRham
