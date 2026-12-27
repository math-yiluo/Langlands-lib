import Langlands.Endoscopy.Rigid.Reductive.CentralDefect
import Langlands.Endoscopy.LocalDuality.ScTorusRootDatumProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Langlands.GroupScheme.Reductive.CenterBaseChangeProof
import Langlands.GroupScheme.HomScheme.ConjugationMap

/-! # Realizing central two-cocycles in the simply connected derived group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Rigid.Reductive

open GroupScheme GroupScheme.GaloisPointComparison GroupScheme.AlgebraicFundamentalGroup
open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
  {G D : GroupScheme (Spec (CommRingCat.of F))}

set_option maxHeartbeats 1400000 in
private theorem cover_defect (hinv : IsLocalInvariant F K inv) (hG : IsConnectedReductive G)
    (a : Choice F G) (α : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → rationalPoints (baseChanged F K a.cover))
    (hα : IsLocallyConstant α)
    (hcen : ∀ p, α p ∈ (center (baseChanged F K a.cover)).carrier (Over.mk (𝟙 _)))
    (hcoc : ∀ σ τ υ, α (σ * τ, υ) * α (σ, τ) =
      rationalConjugate F K a.cover σ (α (τ, υ)) * α (σ, τ * υ)) :
    ∃ n : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K a.cover), IsLocallyConstant n ∧
      ∀ σ τ, n σ * rationalConjugate F K a.cover σ (n τ) = α (σ, τ) * n (σ * τ) := by
  have hsc := a.isCover.isSimplyConnectedCover.isSimplyConnected
  have hscK := isSimplyConnectedFieldExtension F K a.cover hsc
  have : Smooth a.cover.X.hom := hsc.isSemisimple.isConnectedReductive.smooth
  have : IsAffineHom a.cover.X.hom := hsc.isSemisimple.isConnectedReductive.isAffineHom
  have hi := a.scInclusion_isMaximalTorus
  have hiK := maximalTorusBaseChangeForward F K a.cover a.scTorus a.scInclusion hi
  have hsplit := isSplitTorus_baseChange_of_isSepClosure (E := K) a.scTorus hi.1
  obtain ⟨hAff, J, hJ, P, hP, hred, hroot, ρ, hopen, hρ⟩ :=
    LocalDuality.scTorusRootDatum F K G hG a
  have hspan := splitSimplyConnectedCorootSpan K _ hscK _ hsplit _ hiK J P hP hred
  have : Module.Free (ULift.{u} ℤ) (a.scLattice K) :=
    TorusPointsTensorGalois.latticeRepresentation_free F K a.scTorus hsplit
  obtain ⟨w, hwc, hw, hψ⟩ := exists_twist_splits hinv P hspan hroot ρ hopen
  exact exists_cochain_of_twist a.cover hsc.isSemisimple.isConnectedReductive a.scTorus
    a.scInclusion hi P hP ρ hρ w hwc hw hψ α hα hcen hcoc

private theorem self_cover (hD : IsSimplyConnected D) : IsSimplyConnectedCover (𝟙 D) := by
  refine ⟨hD.isSemisimple, hD, isCentralIsogeny_id _, ?_⟩
  intro H q hH hq
  have : IsIso q := hD.central_isogeny_isIso H q hH hq
  refine ⟨CategoryTheory.inv q, IsIso.inv_hom_id q, fun a ha => ?_⟩
  apply (cancel_mono q).mp
  rw [ha, IsIso.inv_hom_id]

set_option maxHeartbeats 1000000 in
/-- For a simply connected derived group `D`, every locally constant Galois
two-cocycle in the scheme-theoretic center is the defect of a locally constant
cochain in `D(K)`. -/
theorem exists_sc_defect (hinv : IsLocalInvariant F K inv) (hG : IsConnectedReductive G)
    {d : D ⟶ G} (hd : IsDerivedSubgroup d) (hD : IsSimplyConnected D)
    (α : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → D.affinePoints (CommAlgCat.of F K))
    (hα : IsLocallyConstant α) (hcen : ∀ p, α p ∈ (center D).carrier _)
    (hcoc : ∀ σ τ υ, α (σ * τ, υ) * α (σ, τ) = σ • α (τ, υ) * α (σ, τ * υ)) :
    ∃ n : (K ≃ₐ[F] K) → D.affinePoints (CommAlgCat.of F K), IsLocallyConstant n ∧
      ∀ σ τ, n σ * σ • n τ = α (σ, τ) * n (σ * τ) := by
  obtain ⟨T⟩ := nonempty_choice F G hG
  let a : Choice F G := ⟨T.torus, T.inclusion, T.isMaximal, D, D, d, 𝟙 D, ⟨hG, hd, self_cover hD⟩⟩
  let e := baseChangeCoeffEquiv F K D
  let β := fun p => e.symm (α p)
  have he (p) : e (β p) = α p := e.apply_symm_apply _
  have hr (σ x) : e (rationalConjugate F K D σ x) = σ • e x :=
    baseChangeCoeffEquiv_rationalConjugate F K D σ x
  have hβ (p) : β p ∈ (center (baseChanged F K D)).carrier (Over.mk (𝟙 _)) := by
    change β p ∈ (center ((GroupScheme.baseChange (baseMap F K)).obj D)).carrier (Over.mk (𝟙 _))
    rw [center_baseChange, HomScheme.mem_baseChange_basePoints_iff]
    change e (β p) ∈ (center D).carrier _
    rw [he]
    exact hcen p
  have hβc (σ τ υ) : β (σ * τ, υ) * β (σ, τ) =
      rationalConjugate F K D σ (β (τ, υ)) * β (σ, τ * υ) := by
    apply e.injective
    rw [map_mul, map_mul, hr, he, he, he, he, hcoc]
  obtain ⟨n, hn, h⟩ := cover_defect hinv hG a β (hα.comp e.symm) hβ hβc
  refine ⟨fun σ => e (n σ), hn.comp e, fun σ τ => ?_⟩
  rw [← hr, ← map_mul, h, map_mul, he]

end Langlands.Endoscopy.Rigid.Reductive
