import Langlands.Representation.Classification.SpehPairHeadCount
import Langlands.Representation.Classification.ProductConstituentContragredient
import Langlands.Representation.Classification.TwoFactorProductConstituentCommutativityProof
import Langlands.Representation.Smooth.Contragredient.ExactProof
import Langlands.Representation.Category.Contragredient

/-!
# Irreducible subrepresentations of a product are quotients of the reversed product

For irreducible smooth representations `σ_1, …, σ_r` of the blocks of `GL_n(F)` and an
irreducible smooth representation `π` of `GL_n(F)`, an embedding
`π ↪ σ_1 × ⋯ × σ_r` gives a surjection `σ_r × ⋯ × σ_1 ↠ π`.

The proof dualizes the embedding, identifies the smooth dual of the product with the
product of the smooth duals, pulls back along the inverse transpose and applies the
theorem of Gelfand and Kazhdan to `π̃` and to the factors.
-/

noncomputable section

namespace Langlands.Classification.SpehPair

open _root_.CategoryTheory GeneralLinear PadicField.TopologicalData

universe uF uV uW

/-- Pullback of an intertwining map along a monoid homomorphism. -/
def intertwiningComp {k G H V W : Type*} [CommRing k] [Monoid G] [Monoid H]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (f : ρ.IntertwiningMap σ) (φ : H →* G) :
    Representation.IntertwiningMap (ρ.comp φ) (σ.comp φ) where
  toLinearMap := f.toLinearMap
  isIntertwining' h := f.isIntertwining' (φ h)

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

set_option maxHeartbeats 1000000 in
/-- An embedding of an irreducible representation `π` into a normalized product
`σ_1 × ⋯ × σ_r` of irreducible smooth blocks gives a surjection of the reversed
product `σ_r × ⋯ × σ_1` onto `π`. -/
theorem exists_surjective_reverse_of_injective {n : ℕ} (hn : 0 < n)
    (B : BlockShape n)
    (σ : letI := T.topology
      ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size i) F.Carrier))
    (hirr : letI := T.topology
      ∀ i, Representation.IsIrreducible (σ i).representation)
    (S : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear n F.Carrier))
    (hS : letI := T.topology; Representation.IsIrreducible S.representation)
    (j : letI := T.topology
      letI := T.generalLinearTopologicalGroup n
      S.representation.IntertwiningMap
        (T.normalizedProductInduced B (fun i => (σ i).representation)))
    (hj : Function.Injective j) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∃ r : (T.normalizedProductInduced B.reverse
        (fun i => (σ i.rev).representation)).IntertwiningMap S.representation,
      Function.Surjective r := by
  let := T.topology
  let : ∀ k : ℕ, IsTopologicalGroup (GeneralLinear k F.Carrier) :=
    fun k => T.generalLinearTopologicalGroup k
  have hcof : ∀ m, CompactOpenCofinal (GeneralLinear m F.Carrier) :=
    fun m => GeneralLinear.compactOpen_cofinal F T m
  have hadm : ∀ i, (σ i).IsAdmissible := fun i =>
    TwoFactorCommutativity.isAdmissible_of_isIrreducible F T _ (σ i).isSmooth (hirr i)
  have hSadm : S.IsAdmissible :=
    TwoFactorCommutativity.isAdmissible_of_isIrreducible F T _ S.isSmooth hS
  let θ := (inverseTranspose n F.Carrier).toMonoidHom
  let P := (T.normalizedProductInductionFunctor B).obj σ
  have hD : Function.Surjective (contragredientMap j) :=
    contragredientMap_surjective_of_injective_of_compact_cofinal (hcof n) S.isSmooth
      P.isSmooth j hj
  have hirr' : ∀ i, Representation.IsIrreducible (σ i).contragredient.representation :=
    fun i => (SmoothRep.isIrreducible_contragredient_iff (hcof _) (σ i) (hadm i)).mpr (hirr i)
  obtain ⟨e2⟩ := nonempty_inverseTranspose_dualProductEquiv T hn B
    (fun i => (σ i).contragredient) hirr'
  obtain ⟨e3⟩ := TwoFactorCommutativity.productSmoothDual F T B
    (fun i => (σ i).representation) hadm
  let e1 := T.normalizedProductInducedEquiv B.reverse
    (fun i => SmoothRep.equivOfIso (SmoothRep.bidualIso (hcof _) (σ i.rev) (hadm i.rev)))
  have hSadm' : S.contragredient.IsAdmissible :=
    (SmoothRep.isAdmissible_contragredient_iff (hcof n) S).mpr hSadm
  have hSirr' : S.contragredient.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff (hcof n) S hSadm).mpr hS
  obtain ⟨gk⟩ := TwoFactorCommutativity.gelfandKazhdan_inverseTranspose F T hn
    S.contragredient.representation hSadm' hSirr'
  let bS := SmoothRep.equivOfIso (SmoothRep.bidualIso (hcof n) S hSadm)
  let D' := intertwiningComp (contragredientMap j) θ
  let e3' := TwoFactorCommutativity.equivComp e3 θ
  refine ⟨bS.symm.toIntertwiningMap.comp (gk.toIntertwiningMap.comp
    (D'.comp (e3'.toIntertwiningMap.comp
      (e2.symm.toIntertwiningMap.comp e1.toIntertwiningMap)))), ?_⟩
  exact bS.symm.toLinearEquiv.surjective.comp (gk.toLinearEquiv.surjective.comp
    (hD.comp (e3'.toLinearEquiv.surjective.comp
      (e2.symm.toLinearEquiv.surjective.comp e1.toLinearEquiv.surjective))))

end Langlands.Classification.SpehPair
