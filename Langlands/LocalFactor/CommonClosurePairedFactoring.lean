import Langlands.LocalFactor.CommonClosurePairedFactoringStatement

/-! # A common finite Galois extension for two closed Weil factoring kernels -/

namespace Langlands.LocalFactor.CommonClosure

open Weil.Local

universe uF uE uQ uR

/-- The two Weil factoring kernels admit a common bound from a finite Galois
extension of `F` containing the image of `E`. Over `E`, the bound is pulled back
along the actual Weil map of the given field embedding. -/
theorem exists_finiteGalois_pairedFactoring :
    PairedFactoringGaloisBoundStatement.{uF, uE, uQ, uR} := by
  intro p hp F E f Q _ _ R _ _ qF qE
  obtain ⟨UF, _, hUFo, hUF⟩ := exists_open_normal_le F (factoringKernelClosure F qF)
    (factoringKernelClosure_isOpen F qF)
  obtain ⟨UE, _, hUEo, hUE⟩ := exists_open_normal_le E (factoringKernelClosure E qE)
    (factoringKernelClosure_isOpen E qE)
  let ι := extensionGaloisMap F E f
  have hι : Topology.IsOpenEmbedding ι :=
    ⟨(extensionGaloisMap_isClosedEmbedding F E f).isEmbedding, extensionGaloisMap_range_isOpen F E f⟩
  let H := UF ⊓ UE.map ι.toMonoidHom
  have hHo : IsOpen (H : Set (Field.absoluteGaloisGroup F.Carrier)) :=
    hUFo.inter (hι.isOpenMap _ hUEo)
  have : CharZero F.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective
  have : IsGalois F.Carrier (AlgebraicClosure F.Carrier) := ⟨⟩
  have : CompactSpace (Field.absoluteGaloisGroup F.Carrier) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure F.Carrier/F.Carrier))
  have : Finite (Field.absoluteGaloisGroup F.Carrier ⧸ H) := H.quotient_finite_of_isOpen hHo
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let U := H.normalCore
  have hUo : IsOpen (U : Set (Field.absoluteGaloisGroup F.Carrier)) :=
    U.isOpen_of_isClosed_of_finiteIndex (H.normalCore_isClosed (H.isClosed_of_isOpen hHo))
  let Uc : ClosedSubgroup (Field.absoluteGaloisGroup F.Carrier) :=
    ⟨U, U.isClosed_of_isOpen hUo⟩
  let K := IntermediateField.fixedField U
  have hK : K.fixingSubgroup = U := InfiniteGalois.fixingSubgroup_fixedField Uc
  have : FiniteDimensional F.Carrier K :=
    (InfiniteGalois.isOpen_iff_finite K).mp (by rw [hK]; exact hUo)
  have hKG : IsGalois F.Carrier K :=
    IsGalois.of_fixedField_normal_subgroup U (hn := H.normalCore_normal)
  refine ⟨⟨K, inferInstance⟩, hKG, ?_, ?_, ?_⟩
  · apply (IntermediateField.le_iff_le U _).mpr
    rw [← extensionGaloisMap_range]
    intro g hg
    obtain ⟨y, _, rfl⟩ := (show g ∈ UE.map ι.toMonoidHom from (H.normalCore_le hg).2)
    exact ⟨y, rfl⟩
  · intro w hw
    change localProjection F w ∈ K.fixingSubgroup at hw
    rw [hK] at hw
    exact hUF w (H.normalCore_le hw).1
  · intro w hw
    change localProjection F (extensionWeilMap F E f w) ∈ K.fixingSubgroup at hw
    rw [hK, localProjection_extensionWeilMap] at hw
    have hmap : ι (localProjection E w) ∈ UE.map ι.toMonoidHom := (H.normalCore_le hw).2
    obtain ⟨y, hy, heq⟩ := Subgroup.mem_map.mp hmap
    exact hUE w ((extensionGaloisMap_injective F E f heq) ▸ hy)

end Langlands.LocalFactor.CommonClosure
