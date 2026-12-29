import Langlands.Endoscopy.Weighted.LocalFaceModel
import Langlands.Endoscopy.Weighted.LocalFaceProjection
import Langlands.Endoscopy.Weighted.KostantGalois
import Langlands.Ngo.PrincipalConstructionProof
import Langlands.GroupScheme.Reductive.QuasiSplitPinnedRealizationProof
import Langlands.GroupScheme.Rational.SemigroupOrderedSemidirect

/-! # The generic fibre of an integral face embedding -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Langlands.LinearAlgebra
open scoped ValuativeRel CategoryTheory.MonObj

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

/-- An equivalence of root data preserving positivity for two bases matches their simple
roots. -/
theorem RootPairing.Equiv.mem_support_iff_of_isPos {J J' : Type v} [Finite J] [Finite J']
    {M M' N N' : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
    {P : RootDatum J M N} {P' : RootDatum J' M' N'} (f : RootPairing.Equiv P P')
    (b : P.Base) (c : P'.Base) (hpos : ∀ i, c.IsPos (f.indexEquiv i) ↔ b.IsPos i) (i : J) :
    i ∈ b.support ↔ f.indexEquiv i ∈ c.support := by
  rw [RootPairing.Base.mem_support_iff_positive_indecomposable P b,
    RootPairing.Base.mem_support_iff_positive_indecomposable P' c, hpos]
  have hf (j : J) : f.weightEquiv (P.root j) = P'.root (f.indexEquiv j) :=
    f.toHom.root_weightMap_apply P P' j
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    intro j l hj hl heq
    obtain ⟨j, rfl⟩ := f.indexEquiv.surjective j
    obtain ⟨l, rfl⟩ := f.indexEquiv.surjective l
    apply h j l ((hpos j).mp hj) ((hpos l).mp hl)
    apply f.weightEquiv.injective
    rw [map_add, hf, hf, hf, heq]
  · rintro ⟨hi, h⟩
    refine ⟨hi, ?_⟩
    intro j l hj hl heq
    apply h (f.indexEquiv j) (f.indexEquiv l) ((hpos j).mpr hj) ((hpos l).mpr hl)
    rw [← hf, ← hf, ← hf, heq, map_add]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]

namespace LocalLevi
local notation "K" => SeparableClosure F
local notation "b" => algebraBaseMap F K
local notation "c" => GroupScheme.baseChange b

local instance affineBaseChangeFace {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] : IsAffineHom ((c).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom b)
  infer_instance

section Chamber
variable {D : BasedDatum} {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  (C : LocalLevi π ρ S)

/-- Pull back the principal cocharacter of the ambient pinning to the common
character lattice. -/
def ambientChamberDirection : D.X →ₗ[ℤ] ℤ :=
  ((latticePairing C.Q.toSplitPinning.torus).flip
    (Ngo.principalCocharacter C.Q.toSplitPinning)).comp C.A.weight.toLinearMap

theorem ambientChamberDirection_invariant (g : Γ) (x : D.X) :
    C.ambientChamberDirection ((ρ g).weightEquiv x) = C.ambientChamberDirection x := by
  obtain ⟨τ, rfl⟩ := π.surj g
  simp only [ambientChamberDirection, LinearMap.comp_apply, LinearMap.flip_apply,
    LinearEquiv.coe_coe, ← C.ambient.action]
  exact KostantGalois.principal_pairing τ C.Q (C.ambient.pinned τ) _

theorem ambientChamberDirection_root (a : C.Q.rootIndex) :
    C.ambientChamberDirection (D.datum.root (C.A.index a : D.I)) = 2 * C.Q.base.height a := by
  simp only [ambientChamberDirection, LinearMap.comp_apply, LinearMap.flip_apply,
    LinearEquiv.coe_coe, C.A.root]
  exact Ngo.pairing_principalCocharacter C.Q.toSplitPinning a

end Chamber

section Face
variable {D D' : BasedDatum} {π : UnramifiedQuotient F Γ}
  {ρ : Γ →* D.datum.Aut} {ρ' : Γ →* D'.datum.Aut} {S : Set D.I} {S' : Set D'.I}
  (C : LocalLevi π ρ S) (C' : LocalLevi π ρ' S')

/-- An identification of the root datum of `C'` with the roots perpendicular to `ν`,
equivariant for the unramified actions, is realized on generic fibres by an embedding of
`C'.G` onto the centralizer of `ν` carrying the torus coordinates as prescribed. -/
theorem exists_genericFace (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (d : D'.X ≃ₗ[ℤ] D.X) (r : D'.I ≃ ↥(C.direction ν).zeros)
    (hroot : ∀ j, d (D'.datum.root j) = D.datum.root (r j))
    (hcoroot : ∀ j x, D'.datum.toLinearMap x (D'.datum.coroot j) =
      D.datum.toLinearMap (d x) (D.datum.coroot (r j)))
    (hgal : ∀ g x, d ((ρ' g).weightEquiv x) = (ρ g).weightEquiv (d x)) :
    ∃ (j : C'.G ⟶ C.G) (iso : C.P.torus ≅ C'.P.torus),
      (Dynamic.centralizer (C.torusMap ν)).IsRepresentedBy j ∧
      CommGroupScheme.groupHom iso.hom ≫ C'.P.inclusion ≫ C'.i ≫ j = C.P.inclusion ≫ C.i ∧
      ∀ χ, (CommGroupScheme.baseChange b).map iso.hom ≫ C'.L.weight χ = C.L.weight (d χ) := by
  classical
  let W := C.faceChart h ν
  have : IsAffineHom W.L.X.hom := W.reductive.isAffineHom
  have : LocallyOfFiniteType W.L.X.hom := W.closed.locallyOfFiniteType
  have : IsAffine W.L.X.left := isAffine_of_isAffineHom W.L.X.hom
  let cut : cocharacterLattice C.Q.torus := ν ≫ C.torus.hom
  let cutK := cocharacterLattice.baseChange b C.Q.torus cut
  let R := orthogonalRootPairing C.Q.rootDatum cutK
  have hindices (a : C.Q.rootIndex) :
      a ∈ orthogonalIndices C.Q.rootDatum cutK ↔ (C.A.index a).val ∈ (C.direction ν).zeros := by
    change C.Q.rootDatum.root' a cutK = 0 ↔ _
    rw [show C.Q.rootDatum.root' a cutK = _ from C.root_direction ν a]
    rfl
  let jx : orthogonalIndices C.Q.rootDatum cutK ≃ (C.direction ν).zeros :=
    (C.A.index.trans (Equiv.Set.univ D.I)).subtypeEquiv hindices
  let : IsAffineHom C.Q.torus.toGrp.X.hom := C.isAffineHom_ambientTorus
  let y : D.X →ₗ[ℤ] ℤ := C'.ambientChamberDirection.comp d.symm.toLinearMap
  have hds (g : Γ) (x : D.X) :
      d.symm ((ρ g).weightEquiv x) = (ρ' g).weightEquiv (d.symm x) := by
    apply d.injective
    rw [hgal, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hy (g : Γ) (x : D.X) : y ((ρ g).weightEquiv x) = y x := by
    change C'.ambientChamberDirection (d.symm _) = C'.ambientChamberDirection (d.symm x)
    rw [hds, ambientChamberDirection_invariant]
  obtain ⟨ξ, hξ⟩ := LocalModel.exists_direction C.ambient y hy
  let e : C'.Q.rootIndex ≃ orthogonalIndices C.Q.rootDatum cutK :=
    ((C'.A.index.trans (Equiv.Set.univ D'.I)).trans r).trans jx.symm
  have he (a : C'.Q.rootIndex) :
      (C.A.index (e a).val : D.I) = (r (C'.A.index a : D'.I) : D.I) :=
    congrArg Subtype.val (jx.apply_symm_apply (r (C'.A.index a : D'.I)))
  have hroot' (a : C'.Q.rootIndex) :
      D.datum.root (C.A.index (e a).val : D.I) = d (D'.datum.root (C'.A.index a : D'.I)) := by
    rw [he, hroot]
  have hheight (a : C'.Q.rootIndex) :
      C.Q.rootDatum.root' (e a).val (cocharacterLattice.baseChange b C.Q.torus ξ) =
        2 * C'.Q.base.height a := by
    rw [hξ, hroot']
    change C'.ambientChamberDirection (d.symm (d _)) = _
    rw [LinearEquiv.symm_apply_apply, ambientChamberDirection_root]
  have hRreg (a : orthogonalIndices C.Q.rootDatum cutK) :
      R.root' a (cocharacterLattice.baseChange b C.Q.torus ξ) ≠ 0 := by
    obtain ⟨a', rfl⟩ := e.surjective a
    change C.Q.rootDatum.root' (e a').val _ ≠ 0
    rw [hheight]
    exact mul_ne_zero (by decide) (C'.Q.base.height_ne_zero a')
  have hr : (Dynamic.centralizer (CommGroupScheme.groupHom cut ≫ C.Q.inclusion)).IsRepresentedBy
      W.i := by
    rw [show CommGroupScheme.groupHom cut ≫ C.Q.inclusion = _ from (C.torusMap_eq ν).symm]
    exact W.centralizer
  let m := Dynamic.torusFactor C.Q.inclusion (CommGroupScheme.groupHom cut) hr
  have hmi : m ≫ W.i = C.Q.inclusion := Dynamic.torusFactor_comp _ _ hr
  have hMK : IsConnectedReductive ((c).obj W.L) :=
    connectedReductiveFieldExtensionStatement F K W.L W.reductive
  have hrep := hr.baseChange b
  rw [← Dynamic.centralizer_baseChange, Dynamic.baseChangeCocharacter_comp,
    ← cocharacterLattice.groupHom_baseChange_dynamic] at hrep
  have hmK : (c).map m ≫ (c).map W.i = (c).map C.Q.inclusion := by rw [← (c).map_comp, hmi]
  have hmaxK : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj C.Q.torus) ((c).map m) :=
    IsMaximalTorus.of_comp (W.closed.baseChange b) (by rw [hmK]; exact C.Q.isMaximalTorus)
  have hroots := dynamicCentralizerRoots K _ C.Q.isConnectedReductive _ C.Q.isSplitTorus _
    C.Q.isMaximalTorus cutK _ ((c).map W.i) (W.closed.baseChange b) hrep hMK ((c).map m) hmK
  have hR : IsRootDatumOf (T := (CommGroupScheme.baseChange b).obj C.Q.torus) ((c).map m) R :=
    C.Q.isRootDatum.orthogonalRootPairing cutK ((c).map W.i) hrep ((c).map m) hmK hroots
  have : C.Q.rootDatum.IsReduced := C.Q.isReduced
  let P := LocalModel.regularPinning m hR ξ hRreg hMK C.Q.isSplitTorus hmaxK
  -- the identification of root data
  let w : characterLattice C'.Q.toSplitPinning.torus ≃ₗ[ℤ]
      characterLattice C.Q.toSplitPinning.torus :=
    (C'.A.weight.symm.trans d).trans C.A.weight
  have hw (a : C'.Q.rootIndex) :
      w (C'.Q.toSplitPinning.rootDatum.root a) = R.root (e a) := by
    change C.A.weight (d (C'.A.weight.symm (C'.Q.toSplitPinning.rootDatum.root a))) =
      C.Q.toSplitPinning.rootDatum.root (e a).val
    rw [← C'.A.root a, LinearEquiv.symm_apply_apply, ← hroot', C.A.root]
  have hpair (a : C'.Q.rootIndex) (χ : D'.X) :
      C.Q.toSplitPinning.rootDatum.toLinearMap (w (C'.A.weight χ))
          (C.Q.toSplitPinning.rootDatum.coroot (e a).val) =
        C'.Q.toSplitPinning.rootDatum.toLinearMap (C'.A.weight χ)
          (C'.Q.toSplitPinning.rootDatum.coroot a) := by
    change C.Q.toSplitPinning.rootDatum.toLinearMap
      (C.A.weight (d (C'.A.weight.symm (C'.A.weight χ)))) _ = _
    rw [LinearEquiv.symm_apply_apply, C.A.pairing, C'.A.pairing, he, ← hcoroot]
  let f : RootPairing.Equiv C'.Q.toSplitPinning.rootDatum P.toSplitPinning.rootDatum :=
    { weightMap := w.toLinearMap
      coweightMap := (R.flip.toPerfPair.trans
        (w.dualMap.trans C'.Q.toSplitPinning.rootDatum.flip.toPerfPair.symm)).toLinearMap
      indexEquiv := e
      weight_coweight_transpose := by ext; simp; rfl
      root_weightMap := by
        ext a
        exact hw a
      coroot_coweightMap := by
        ext i
        simp only [Function.comp_apply]
        apply C'.Q.toSplitPinning.rootDatum.flip.toPerfPair.injective
        ext x
        obtain ⟨χ, rfl⟩ := C'.A.weight.surjective x
        simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
        have h := hpair (e.symm i) χ
        rw [Equiv.apply_symm_apply] at h
        exact h
      bijective_weightMap := w.bijective
      bijective_coweightMap := LinearEquiv.bijective _ }
  -- the chamber of `ξ` matches the positive roots of `C'.Q`
  have hpos (a : C'.Q.rootIndex) :
      P.toSplitPinning.base.IsPos (f.indexEquiv a) ↔ C'.Q.toSplitPinning.base.IsPos a := by
    have h1 := IsRootDatumOf.regularCocharacterBase_isPos (hP := hR)
      (ν := cocharacterLattice.baseChange b C.Q.torus ξ) (hν := hRreg) (a := e a)
    rw [← hR.1] at h1
    refine h1.trans ?_
    change 0 < C.Q.rootDatum.root' (e a).val (cocharacterLattice.baseChange b C.Q.torus ξ) ↔
      0 < C'.Q.base.height a
    rw [hheight]
    constructor <;> intro h <;> omega
  have hbase (a : C'.Q.rootIndex) : a ∈ C'.Q.toSplitPinning.base.support ↔
      f.indexEquiv a ∈ P.toSplitPinning.base.support :=
    RootPairing.Equiv.mem_support_iff_of_isPos f _ _ hpos a
  -- the identification is Galois equivariant
  have hgal' (σ : K ≃ₐ[F] K) :
      RootPairing.Equiv.comp f (C'.Q.galoisAction σ) =
        RootPairing.Equiv.comp (P.galoisAction σ) f := by
    apply LocalModel.equiv_ext_of_weightMap
    intro x
    obtain ⟨χ, rfl⟩ := C'.A.weight.surjective x
    have h2 : (P.galoisAction σ).weightEquiv (C.A.weight (d χ)) =
        C.A.weight ((ρ (π.proj σ)).weightEquiv (d χ)) := C.ambient.action σ (d χ)
    change w ((C'.Q.galoisAction σ).weightEquiv (C'.A.weight χ)) =
      (P.galoisAction σ).weightEquiv (w (C'.A.weight χ))
    rw [C'.ambient.action σ χ]
    change C.A.weight (d (C'.A.weight.symm (C'.A.weight _))) =
      (P.galoisAction σ).weightEquiv (C.A.weight (d (C'.A.weight.symm (C'.A.weight χ))))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, h2, hgal]
  obtain ⟨eG, τ, hinc, hcow⟩ := quasiSplitPinnedRealization F K C'.G W.L C'.Q P
    (fun σ => (C'.ambient.pinned σ).based) f hbase hgal'
  -- the torus isomorphism induces `w` on characters
  have hc (t : cocharacterLattice ((CommGroupScheme.baseChange b).obj P.torus)) :
      f.coweightEquiv t = t ≫ (CommGroupScheme.baseChange b).map τ.inv := by
    apply f.coweightEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply, ← hcow]
    change t = (t ≫ (CommGroupScheme.baseChange b).map τ.inv) ≫
      (CommGroupScheme.baseChange b).map τ.hom
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, τ.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have hτ (x : characterLattice ((CommGroupScheme.baseChange b).obj C'.Q.torus)) :
      (CommGroupScheme.baseChange b).map τ.inv ≫ x = w x := by
    apply R.toPerfPair.injective
    ext t
    change R.toLinearMap _ t = P.toSplitPinning.rootDatum.toLinearMap (f.weightEquiv x) t
    rw [RootPairing.Equiv.toLinearMap_weightEquiv f x t, hc]
    change R.toLinearMap _ t = C'.Q.rootDatum.toLinearMap x _
    rw [hR.1, C'.Q.isRootDatum.1, latticePairing_apply, latticePairing_apply, Category.assoc]
  have hwχ (χ : D'.X) : w (C'.A.weight χ) = C.A.weight (d χ) := by
    change C.A.weight (d (C'.A.weight.symm (C'.A.weight χ))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨eG.hom ≫ W.i, C.torus ≪≫ τ.symm ≪≫ C'.torus.symm, W.centralizer.precomp_iso eG,
    ?_, ?_⟩
  · have h3 : CommGroupScheme.groupHom (C.torus ≪≫ τ.symm ≪≫ C'.torus.symm).hom ≫
        C'.P.inclusion ≫ C'.i ≫ eG.hom ≫ W.i =
        CommGroupScheme.groupHom (C.torus ≪≫ τ.symm ≪≫ C'.torus.symm).hom ≫
          CommGroupScheme.groupHom C'.torus.hom ≫ CommGroupScheme.groupHom τ.hom ≫
            m ≫ W.i := by
      rw [reassoc_of% C'.commutes, reassoc_of% hinc]
      rfl
    rw [h3, hmi, C.commutes]
    have h4 : (C.torus ≪≫ τ.symm ≪≫ C'.torus.symm).hom ≫ C'.torus.hom ≫ τ.hom =
        C.torus.hom := by simp
    change CommGroupScheme.groupHom
      ((C.torus ≪≫ τ.symm ≪≫ C'.torus.symm).hom ≫ C'.torus.hom ≫ τ.hom) ≫ C.Q.inclusion = _
    rw [h4]
    rfl
  · intro χ
    rw [← C'.lattice χ, ← C.lattice (d χ), ← CategoryTheory.Functor.map_comp_assoc]
    have h5 : (C.torus ≪≫ τ.symm ≪≫ C'.torus.symm).hom ≫ C'.torus.hom =
        C.torus.hom ≫ τ.inv := by simp
    rw [h5, CategoryTheory.Functor.map_comp, Category.assoc, hτ, hwχ]

end Face

end LocalLevi
end Langlands.Endoscopy.Weighted
