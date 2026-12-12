import Langlands.BaseChange.Unitary.SimilitudeLeviProductNorm

/-! # Cyclic action and regularity on similitude Levi factors -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Langlands.GeneralLinear Langlands.Shimura

open private matrixUnitCoordinates from Langlands.BaseChange.Unitary.SimilitudeLeviProductCoordinates

namespace Langlands.BaseChange.Unitary

universe u v z w a b r

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n) (B : BlockShape n)

/-- The projection of a Levi with a middle block to its smaller similitude group. -/
def leviMiddleProjection (P : StandardLeviShape C.unitary) (hP : ∀ w, P.blocks w = B)
    (hB : B.reverse = B) (i : MiddleBlock B) :
    C.standardLevi P →* (C.antidiagonalRank (B.size i.val)).G :=
  (C.middleBlockEquivContinuous B i).toMulEquiv.toMonoidHom.comp
    ((MonoidHom.snd _ _).comp (C.leviProductEquiv B P hP hB).toMulEquiv.toMonoidHom)

@[simp] theorem linearMatrix_leviMiddleProjection (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (i : MiddleBlock B)
    (x : C.standardLevi P) :
    (C.antidiagonalRank (B.size i.val)).linearMatrix
        (C.leviMiddleProjection B P hP hB i x) = C.leviBlocks B P hP x i.val :=
  C.linearMatrix_middleBlockEquivContinuous B i ((C.leviProductEquiv B P hP hB x).2)

@[simp] theorem multiplier_leviMiddleProjection (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) (i : MiddleBlock B)
    (x : C.standardLevi P) :
    (C.antidiagonalRank (B.size i.val)).multiplier
        (C.leviMiddleProjection B P hP hB i x) = C.multiplier x.val := rfl

private theorem charpoly_reindexed_levi (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (x : C.standardLevi P) (w : C.unitary.W) :
    ((C.matrixUnit x.val).val w).charpoly =
      ∏ i : Fin B.length,
        ((C.leviBlocks B P hP x i).val.map (Pi.evalRingHom C.unitary.B w)).charpoly := by
  classical
  let A (i : Fin B.length) :=
    (C.leviBlocks B P hP x i).val.map (Pi.evalRingHom C.unitary.B w)
  let Q : Matrix B.Index B.Index (C.unitary.B w) := Matrix.blockDiagonal' A
  have hQ : Matrix.reindex B.indexEquiv B.indexEquiv Q = (C.matrixUnit x.val).val w := by
    change (Matrix.reindex B.indexEquiv B.indexEquiv
      (Matrix.blockDiagonal' (fun i => (C.leviBlocks B P hP x i).val.map
        (Pi.evalRingHom C.unitary.B w)))) = _
    rw [← Matrix.blockDiagonal'_map _ _ (Pi.evalRingHom C.unitary.B w).map_zero]
    change (B.leviEmbedding C.M (C.leviBlocks B P hP x)).val.map
      (Pi.evalRingHom C.unitary.B w) = _
    rw [C.leviEmbedding_leviBlocks B P hP x]
    rfl
  have htri : Q.BlockTriangular Sigma.fst := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij
    exact Matrix.blockDiagonal'_apply_ne A a b (ne_of_gt hij)
  have hsurj : Function.Surjective (Sigma.fst : B.Index → Fin B.length) :=
    fun i => ⟨⟨i, ⟨0, B.positive i⟩⟩, rfl⟩
  have hblock (i : Fin B.length) : (Q.toSquareBlock Sigma.fst i).charpoly = (A i).charpoly := by
    let e := Equiv.sigmaSubtype (β := fun j : Fin B.length => Fin (B.size j)) i
    have he : Matrix.reindex e e (Q.toSquareBlock Sigma.fst i) = A i := by
      ext a b
      exact Matrix.blockDiagonal'_apply_eq A i a b
    rw [← he, Matrix.charpoly_reindex]
  rw [← hQ, Matrix.charpoly_reindex, htri.charpoly, Finset.image_univ_of_surjective hsurj]
  exact Finset.prod_congr rfl fun i _ => hblock i

/-- Regularity of a Levi element implies regularity of each diagonal block
in every coefficient field. -/
theorem separable_charpoly_leviBlock (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) {x : C.standardLevi P} (hx : C.IsRegularSemisimple x.val)
    (i : Fin B.length) (w : C.unitary.W) :
    ((C.leviBlocks B P hP x i).val.map (Pi.evalRingHom C.unitary.B w)).charpoly.Separable := by
  have hw := hx w
  rw [C.charpoly_reindexed_levi B P hP x w] at hw
  exact hw.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

/-- With field coefficients each block has separable characteristic polynomial
over the coefficient field. -/
theorem separable_charpoly_leviBlock_of_isField (hField : IsField C.M) (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) {x : C.standardLevi P} (hx : C.IsRegularSemisimple x.val)
    (i : Fin B.length) (w : C.unitary.W) :
    (C.leviBlocks B P hP x i).val.charpoly.Separable := by
  have hw := C.separable_charpoly_leviBlock B P hP hx i w
  rw [Matrix.charpoly_map] at hw
  let _ : Field C.M := hField.toField
  exact (Polynomial.separable_map (Pi.evalRingHom C.unitary.B w)).mp hw

/-- The middle similitude element of a regular Levi element is regular. -/
theorem isRegularSemisimple_leviMiddleProjection (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B) {x : C.standardLevi P}
    (hx : C.IsRegularSemisimple x.val) (i : MiddleBlock B) :
    (C.antidiagonalRank (B.size i.val)).IsRegularSemisimple
      (C.leviMiddleProjection B P hP hB i x) := by
  intro w
  change (((C.antidiagonalRank (B.size i.val)).linearMatrix
    (C.leviMiddleProjection B P hP hB i x)).val.map
      (Pi.evalRingHom C.unitary.B w)).charpoly.Separable
  rw [C.linearMatrix_leviMiddleProjection]
  exact C.separable_charpoly_leviBlock B P hP hx i.val w

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (E : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) (B : BlockShape n)

/-- The cyclic action on the middle factor is the action of the datum of its rank. -/
theorem leviMiddleProjection_leviAction (P : StandardLeviShape E.base.unitary)
    (hPL : ∀ w, (E.upperLeviShape P).blocks w = B) (hB : B.reverse = B)
    (i : SimilitudeModel.MiddleBlock B) [NeZero (B.size i.val)]
    (δ : E.upper.standardLevi (E.upperLeviShape P)) :
    E.upper.leviMiddleProjection B (E.upperLeviShape P) hPL hB i (E.leviAction P δ) =
      (E.antidiagonalRank (B.size i.val)).action
        (E.upper.leviMiddleProjection B (E.upperLeviShape P) hPL hB i δ) := by
  let D := E.antidiagonalRank (B.size i.val)
  apply Subtype.ext
  apply Prod.ext
  · apply (matrixUnitCoordinates D.upper).injective
    exact (E.upper.linearMatrix_leviMiddleProjection B _ hPL hB i (E.leviAction P δ)).trans
      ((E.leviBlocks_leviAction B P hPL δ i.val).trans
        (congrArg (E.linearBlockAction (B.size i.val))
          (E.upper.linearMatrix_leviMiddleProjection B _ hPL hB i δ).symm))
  · exact E.action_multiplier δ.val

/-- With no middle block, the generator acts on the remaining multiplier by
its action on the units of the multiplier algebra. -/
theorem leviProductMultiplier_leviAction (P : StandardLeviShape E.base.unitary)
    (hPL : ∀ w, (E.upperLeviShape P).blocks w = B) (hB : B.reverse = B)
    (h : IsEmpty (SimilitudeModel.MiddleBlock B))
    (δ : E.upper.standardLevi (E.upperLeviShape P)) :
    E.upper.middleBlockEquivMultiplierContinuous B h
        (E.upper.leviProductEquiv B (E.upperLeviShape P) hPL hB (E.leviAction P δ)).2 =
      Units.map E.generator.toRingHom.toMonoidHom (E.upper.middleBlockEquivMultiplierContinuous B h
        (E.upper.leviProductEquiv B (E.upperLeviShape P) hPL hB δ).2) :=
  E.action_multiplier δ.val

omit [NeZero n] in
private theorem isNormOf_middle_iff (P : StandardLeviShape E.base.unitary)
    (hP : ∀ w, P.blocks w = B) (hPL : ∀ w, (E.upperLeviShape P).blocks w = B)
    (hB : B.reverse = B) (γ : E.base.standardLevi P)
    (δ : E.upper.standardLevi (E.upperLeviShape P)) (i : SimilitudeModel.MiddleBlock B)
    [NeZero (B.size i.val)] :
    (E.antidiagonalRank (B.size i.val)).IsNormOf (E.base.leviMiddleProjection B P hP hB i γ)
        (E.upper.leviMiddleProjection B (E.upperLeviShape P) hPL hB i δ) ↔
      E.base.multiplier γ.val = E.scalarNorm (E.upper.multiplier δ.val) ∧
      ∃ t : GeneralLinear (B.size i.val) E.upper.M,
        MulAut.conj t (E.linearBlockExtend (B.size i.val) (E.base.leviBlocks B P hP γ i.val)) =
          orderedNorm (E.linearBlockAction (B.size i.val)) E.degree
            (E.upper.leviBlocks B (E.upperLeviShape P) hPL δ i.val) := by
  let D := E.antidiagonalRank (B.size i.val)
  let x := E.base.leviMiddleProjection B P hP hB i γ
  let y := E.upper.leviMiddleProjection B (E.upperLeviShape P) hPL hB i δ
  change D.IsNormOf x y ↔ _
  have he : D.upper.linearMatrix (D.baseChange x) =
      E.linearBlockExtend (B.size i.val) (E.base.leviBlocks B P hP γ i.val) :=
    congrArg (E.linearBlockExtend (B.size i.val))
      (E.base.linearMatrix_leviMiddleProjection B P hP hB i γ)
  have hn : D.upper.linearMatrix (D.norm y) =
      orderedNorm (E.linearBlockAction (B.size i.val)) E.degree
        (E.upper.leviBlocks B (E.upperLeviShape P) hPL δ i.val) := by
    change D.upper.linearMatrix (orderedNorm D.action E.degree y) = _
    rw [orderedNorm_hom D.upper.linearMatrix D.action (E.linearBlockAction (B.size i.val))
      (fun _ => rfl)]
    exact congrArg (orderedNorm (E.linearBlockAction (B.size i.val)) E.degree)
      (E.upper.linearMatrix_leviMiddleProjection B _ hPL hB i δ)
  unfold IsNormOf
  apply and_congr Iff.rfl
  refine (matrixUnitCoordinates D.upper).exists_congr fun t => ?_
  rw [← (matrixUnitCoordinates D.upper).injective.eq_iff]
  change matrixUnitCoordinates D.upper (MulAut.conj t (D.upper.matrixUnit (D.baseChange x))) =
      D.upper.linearMatrix (D.norm y) ↔ _
  have hmap : matrixUnitCoordinates D.upper (MulAut.conj t (D.upper.matrixUnit (D.baseChange x))) =
      MulAut.conj (matrixUnitCoordinates D.upper t) (D.upper.linearMatrix (D.baseChange x)) := by
    simp only [MulAut.conj_apply, map_mul, map_inv]
    rfl
  rw [hmap, he, hn]
  rfl

/-- When a middle block is present, Levi norm conjugacy is the leading
linear norm conditions together with the smaller similitude norm condition. -/
theorem isLeviNormOf_iff_leading_middle (P : StandardLeviShape E.base.unitary)
    (hP : ∀ w, P.blocks w = B) (hPL : ∀ w, (E.upperLeviShape P).blocks w = B)
    (hB : B.reverse = B) (γ : E.base.standardLevi P)
    (δ : E.upper.standardLevi (E.upperLeviShape P)) (i : SimilitudeModel.MiddleBlock B)
    [NeZero (B.size i.val)] :
    E.IsLeviNormOf P γ δ ↔
      (∀ j : SimilitudeModel.LeadingBlock B, ∃ t : GeneralLinear (B.size j.val) E.upper.M,
        MulAut.conj t (E.linearBlockExtend (B.size j.val) (E.base.leviBlocks B P hP γ j.val)) =
          orderedNorm (E.linearBlockAction (B.size j.val)) E.degree
            (E.upper.leviBlocks B (E.upperLeviShape P) hPL δ j.val)) ∧
      (E.antidiagonalRank (B.size i.val)).IsNormOf (E.base.leviMiddleProjection B P hP hB i γ)
        (E.upper.leviMiddleProjection B (E.upperLeviShape P) hPL hB i δ) := by
  have h := E.isLeviNormOf_iff_retainedBlocks B P hP hPL hB γ δ
  dsimp only at h
  rw [h, E.isNormOf_middle_iff B P hP hPL hB γ δ i]
  constructor
  · rintro ⟨hμ, hleft, hmid⟩
    exact ⟨hleft, hμ, hmid i⟩
  · rintro ⟨hleft, hμ, hmid⟩
    refine ⟨hμ, hleft, fun j => ?_⟩
    obtain rfl : j = i := Subsingleton.elim _ _
    exact hmid

/-- When there is no middle block, Levi norm conjugacy is the leading
linear norm conditions together with the determinant norm on the multiplier. -/
theorem isLeviNormOf_iff_leading_multiplier (P : StandardLeviShape E.base.unitary)
    (hP : ∀ w, P.blocks w = B) (hPL : ∀ w, (E.upperLeviShape P).blocks w = B)
    (hB : B.reverse = B) (h : IsEmpty (SimilitudeModel.MiddleBlock B))
    (γ : E.base.standardLevi P) (δ : E.upper.standardLevi (E.upperLeviShape P)) :
    E.IsLeviNormOf P γ δ ↔
      (∀ j : SimilitudeModel.LeadingBlock B, ∃ t : GeneralLinear (B.size j.val) E.upper.M,
        MulAut.conj t (E.linearBlockExtend (B.size j.val) (E.base.leviBlocks B P hP γ j.val)) =
          orderedNorm (E.linearBlockAction (B.size j.val)) E.degree
            (E.upper.leviBlocks B (E.upperLeviShape P) hPL δ j.val)) ∧
      E.base.multiplier γ.val = E.scalarNorm (E.upper.multiplier δ.val) := by
  have hnorm := E.isLeviNormOf_iff_retainedBlocks B P hP hPL hB γ δ
  dsimp only at hnorm
  rw [hnorm]
  exact ⟨fun ⟨hμ, hleft, _⟩ => ⟨hleft, hμ⟩, fun ⟨hleft, hμ⟩ => ⟨hμ, hleft, h.elim⟩⟩

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
