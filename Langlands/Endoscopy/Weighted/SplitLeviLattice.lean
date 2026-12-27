import Langlands.Endoscopy.Weighted.ToralUnramifiedTransport
import Langlands.Endoscopy.Weighted.FacetHyperspecialToral
import Langlands.GroupScheme.IntegralModel.BaseChangeCoefficientHom
import Langlands.GroupScheme.Torus.FibrewiseMaximalTransport

/-! # Integral split coordinates for the pinned Levi over the separable closure -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLevi.ToralModel
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois LocalGalois.Separable Facet
open scoped ValuativeRel CategoryTheory.MonObj
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 14000

attribute [local instance] Facet.affineBaseChange splitNormedField splitUltrametric splitComplete
  splitHasExtension splitIntegerAlgebra splitScalarTower splitHenselian splitResidue

private theorem model_split {R k : Type u} [CommRing R] [IsDomain R] [Field k]
    [Algebra R k] [IsFractionRing R k] [HenselianLocalRing R]
    [IsSepClosed (IsLocalRing.ResidueField R)]
    {T G : GroupScheme (Spec (CommRingCat.of k))}
    {B : IntegralModel R k T} {M : IntegralModel R k G} {f : T ⟶ G}
    [IsCommMonObj B.group.X] (m : B.Hom M f) (ht : RelativeTorus.IsTorus B.group)
    (hc : IsClosedSubgroup m.hom)
    (hm : IsFibrewiseMaximalTorus (T := { toGrp := B.group }) m.hom) :
    ∃ (I : Type u) (_ : Fintype I)
      (j : splitTorus (Spec (CommRingCat.of R)) I ⟶ M.group)
      (φ : splitTorus (Spec (CommRingCat.of k)) I ≅ T),
      IsClosedSubgroup j ∧ IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) j ∧
      M.genericSplitTorusHom j = φ.hom ≫ f := by
  let sd := RelativeTorus.henselianSplitting (R := R) (k := IsLocalRing.ResidueField R)
    IsLocalRing.residue_surjective ht
  let I := sd.index
  let : Fintype I := Fintype.ofFinite I
  let e : B.group ≅ splitTorus (Spec (CommRingCat.of R)) I := sd.iso
  let φ := (splitTorus.baseChangeIso (Spec.algebraMap R k) I).symm ≪≫
    (GroupScheme.baseChange (Spec.algebraMap R k)).mapIso e.symm ≪≫ B.genericIso
  refine ⟨I, inferInstance, e.inv ≫ m.hom, φ, IsClosedSubgroup.iso_comp e.symm hc,
    hm.iso_comp (T' := splitTorus.commGroupScheme (Spec (CommRingCat.of R)) I) e.symm, ?_⟩
  rw [IntegralModel.genericSplitTorusHom, IntegralModel.genericHom,
    Functor.map_comp, Category.assoc, m.generic_comm]
  simp only [φ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} (A : C.ToralModel)
local notation "K" => SeparableClosure F
local notation "O" => extensionIntegers F (SeparableClosure F)
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- The integral Levi model after scalar extension to the valuation ring of
the separable closure, where the pinned torus splits. -/
abbrev splitModel := A.levi.baseChange O K

/-- The pinned torus comes from a split fibrewise maximal torus of the Levi model
once the coefficients extend to the integers of the separable closure. -/
theorem exists_splitTorus :
    ∃ (I : Type u) (_ : Fintype I)
      (j : splitTorus (Spec (CommRingCat.of O)) I ⟶ A.splitModel.group)
      (φ : splitTorus (Spec (CommRingCat.of K)) I ≅ C.P.toSplitPinning.torus.toGrp),
      IsClosedSubgroup j ∧ IsFibrewiseMaximalTorus (T := splitTorus.commGroupScheme _ I) j ∧
      A.splitModel.genericSplitTorusHom j = φ.hom ≫ C.P.toSplitPinning.inclusion := by
  let : Smooth C.M.X.hom := C.redM.smooth
  let : Smooth A.levi.group.X.hom := A.reductive.smooth
  let : IsAffineHom A.levi.group.X.hom := A.reductive.isAffineHom
  let : IsCommMonObj A.torus.group.X := A.relative.isCommMonObj
  have hmax := (maximalTorusBaseChange F K C.M _ C.P.inclusion
    C.P.isTorus_torus C.P.isClosedSubgroup_inclusion).mpr C.P.isMaximalTorus
  obtain ⟨hc, hm⟩ := A.map.isClosedSubgroup_isFibrewiseMaximalTorus A.reductive hmax
    A.relative.isReductive
  let b := Spec.algebraMap ↥𝒪[F] O
  have ht : RelativeTorus.IsTorus (A.torus.baseChange O K).group := A.relative.baseChange b
  let : IsCommMonObj (A.torus.baseChange O K).group.X := ht.isCommMonObj
  exact model_split (A.map.baseChangeCoefficients O K) ht (hc.baseChange b) (hm.baseChange b)

/-- A primitive simple vector measured in the ambient lattice is primitive
in the Lie lattice of the split Levi model. -/
theorem primitive (h : C.Integral) (a : C.P.base.support) (z : K) :
    (GenericLie.equiv O _).symm (z • (C.P.pinning.rootVector a :
      Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap F K)).obj C.M) K))) ∈
        A.splitModel.lieLattice ↔
      z ∈ (algebraMap O K).range := by
  let m := A.inclusion.baseChangeCoefficients O K
  have hc : IsClosedSubgroup m.hom := A.closed.baseChange _
  have he := h.levi a z
  rw [← Lie.kernelBaseChangeLinearEquiv_target F K K C.i,
    ← map_smul, mem_geometricLattice_iff_split, integers_iff, LocalModel.extendedLie,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at he
  rw [m.mem_lieLattice_iff hc, GenericLie.map_apply, LinearEquiv.apply_symm_apply, map_smul]
  exact he

/-- Integral character values suffice for integrality of the toral Lie vector. -/
theorem toral_mem {Z : ToralPoint D (SeparableClosure F)} (hZ : ∀ χ, 0 ≤ ν (Z χ))
    {ξ : lieKernel C.P.toSplitPinning.torus.toGrp K} (hξ : IsToralTangent ξ (C.L.coordinates Z)) :
    (GenericLie.equiv O _).symm (toralVector C.P.toSplitPinning ξ) ∈ A.splitModel.lieLattice := by
  classical
  obtain ⟨I, hI, j, φ, -, -, hj⟩ := A.exists_splitTorus
  have : IsAffineHom (splitTorus (Spec (CommRingCat.of K)) I).X.hom :=
    isAffineHom_splitTorus_spec _ I
  have : IsAffineHom (splitTorus (Spec (CommRingCat.of O)) I).X.hom :=
    isAffineHom_splitTorus_spec _ I
  let ζ := Additive.ofMul (Lie.targetMap φ.inv K ξ)
  let v := (splitTorus.infinitesimalLinearEquiv (R := CommRingCat.of K) I K).symm ζ
  have hv : splitTorus.infinitesimalLinear (R := CommRingCat.of K) I K v = ζ :=
    (splitTorus.infinitesimalLinearEquiv (R := CommRingCat.of K) I K).apply_symm_apply ζ
  have hint (i : I) : 0 ≤ ν (v i) := by
    let χ := (splitTorus.characterLatticeEquiv K I).symm (Pi.single i 1)
    let ψ := characterLattice.comapIso φ.symm χ
    obtain ⟨x, hx⟩ := C.L.weight.surjective ψ
    have hd := splitTorus.characterValue_infinitesimalPoint K I χ v
    rw [AddEquiv.apply_symm_apply] at hd
    have hsum : ∑ l, (((Pi.single i (1 : ℤ) : I → ℤ) l : ℤ) : K) * v l = v i := by
      simp [Pi.single_apply]
    have ht : (splitTorus.infinitesimalPoint (R := CommRingCat.of K) I K v).val =
        ξ.val ≫ φ.inv.hom.hom := congrArg (fun t => t.toMul.val) hv
    have he : Lie.characterValue ψ ξ.val = Lie.characterValue χ (ξ.val ≫ φ.inv.hom.hom) :=
      Lie.characterValue_comp _ _ _
    have hz := hξ ψ
    rw [he, ← ht, hd, hsum, ← hx, LeviCoordinates.coordinates_apply] at hz
    exact (show Z x = v i from hz) ▸ hZ x
  choose vO hvO using fun i => (integers_iff (v i)).mp (hint i)
  let t := splitTorus.infinitesimalLinear (R := CommRingCat.of O) I O vO
  have hl := (IntegralModel.splitTorusModelHom A.splitModel j).lieMap_naturality t
  rw [IntegralModel.splitTorusModel_lieMap_infinitesimalLinear, funext hvO, hv,
    GenericLie.map_apply, LinearEquiv.apply_symm_apply] at hl
  have hm : Lie.targetMapLinear (A.splitModel.genericSplitTorusHom j) K ζ =
      toralVector C.P.toSplitPinning ξ := by
    rw [hj]
    apply Additive.toMul.injective
    apply Subtype.ext
    change (ξ.val ≫ φ.inv.hom.hom) ≫ (φ.hom ≫ C.P.toSplitPinning.inclusion).hom.hom =
      ξ.val ≫ C.P.toSplitPinning.inclusion.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc, ← Category.assoc φ.inv.hom.hom, ← Grp.comp_hom_hom,
      Iso.inv_hom_id, Grp.id_hom_hom, Category.id_comp]
  rw [hm] at hl
  exact ⟨_, hl⟩

end Langlands.Endoscopy.Weighted.LocalLevi.ToralModel
