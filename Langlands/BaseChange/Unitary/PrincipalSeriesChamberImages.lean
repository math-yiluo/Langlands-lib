import Langlands.BaseChange.Unitary.PrincipalSeriesChamberPairs
import Langlands.BaseChange.Unitary.PrincipalSeriesStandardOperator
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixDetection
import Langlands.BaseChange.Unitary.UnramifiedRadialFactors

/-! # The level Levi and the open-cell weight in a pair of weak chambers -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel.MatrixChart

open PrincipalSeries PrincipalSeries.BorelData Langlands.Group.RelativeWeyl StandardLeviShape
open Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n}
  {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {B : BorelData G} (M : C.MatrixChart B) {T : TorusCoordinates B} {R : RootData T}
  {P : Option (StandardLeviShape C.unitary)}

/-- The level shape for the target of an intertwining operator. -/
def targetShape (hR : C.HasMatrixRootData T R M.incl P) (a : B.UnramifiedCharacter)
    (ha : R.IsAntidominant a) : StandardLeviShape C.unitary :=
  levelShape P (M.lambda T a) (M.isLevelParameter_lambda T R hR a ha)

/-- For any detecting weight confined to the target level Levi, a map nonzero on the
spherical vector gives an irreducible spherical image. -/
def HasLevelImages (hR : C.HasMatrixRootData T R M.incl P) (hB : B.IsIwasawa) : Prop :=
  ∀ (a : B.UnramifiedCharacter) (ha : R.IsAntidominant a) (d : B.UnramifiedCharacter)
    (η : B.borel.M →* ℂ),
    (∀ y : B.W, B.jacquetWeight a y = η →
      M.hom ((Quotient.out y : normalizer B.borel.M) : G) ∈ C.standardLevi (M.targetShape hR a ha)) →
    B.DetectsQuotients (B.principalSeries d) η →
    ∀ j : (B.principalSeries d).representation.IntertwiningMap (B.principalSeries a).representation,
      j (hB.sphericalVector d) ≠ 0 → B.HasSphericalImage d a

theorem hom_out_mem_targetShape (hR : C.HasMatrixRootData T R M.incl P)
    (hb : M.PreservesBlocks P) {d a : B.UnramifiedCharacter} (h : M.ChamberPair P R d a)
    (x y : B.WeylRepresentative) (hx : M.model.weylPerm x.classOf = blockReversal P)
    (hy : B.jacquetWeight a y.classOf = B.jacquetWeight d x.classOf) :
    M.hom ((Quotient.out y.classOf : normalizer B.borel.M) : G) ∈
      C.standardLevi (M.targetShape hR a h.anti) := by
  have he : y.translate a = x.translate d := by
    apply UnramifiedCharacter.ext'
    apply MonoidHom.ext
    intro t
    have ht := DFunLike.congr_fun hy t
    simp only [jacquetWeight, MonoidHom.comp_apply, MonoidHom.mul_apply, Units.coeHom_apply,
      Units.val_mul] at ht
    exact Units.ext (mul_left_cancel₀ (Units.ne_zero _) ht)
  apply C.mem_standardLevi_of_perm _ (M.toPi_out y.classOf)
  intro w i
  rw [targetShape, coordinateBlock_levelShape_eq_iff]
  constructor
  · cases P with
    | none => rfl
    | some Q => exact congrArg Fin.val (hb y.classOf Q rfl w i)
  · have hl := congrArg (fun χ => M.lambda T χ (w, M.model.weylPerm y.classOf w i)) he
    simp only [M.lambda_translate R, hx, h.reversed] at hl
    simpa using hl.symm

variable [T2Space G] [SecondCountableTopology G] [SigmaCompactSpace G]
  [CompactSpace (Induction.LeftQuotient B.borel.P)]

/-- Combine the matrix hypotheses for the open cell and standard intertwiner with
restriction to the level Levi. -/
theorem sphericalSubrepresentationStatement (hR : C.HasMatrixRootData T R M.incl P)
    (hB : B.IsIwasawa) (hc : B.SphericalCFunctionStatement R)
    (hL : M.HasLevelImages hR hB) (hp : M.HasBlockPermutations P) (hb : M.PreservesBlocks P)
    (hP : ∀ Q ∈ P, ∀ g, M.hom g ∈ C.standardLevi Q)
    (hX : Topology.IsEmbedding M.model.toHom)
    (hop : ∀ g, g ∈ B.opposite ↔ M.model.toHom g ∈ piLower n C.unitary.B)
    (θ : G ≃ₜ* G) (hθ : ∀ g s, M.model.toHom (θ g) s = inverseTranspose n (C.unitary.B s)
      (M.model.toHom g s))
    (hfac : ∀ x ∈ normalizer B.borel.M, ∀ u ∈ B.borel.U,
      ∀ a b : (∀ s, GeneralLinear n (C.unitary.B s)),
      a ∈ piUpper n C.unitary.B → (M.model.toHom x)⁻¹ * a * M.model.toHom x ∈ piUpper n C.unitary.B →
      b ∈ piUpper n C.unitary.B → (M.model.toHom x)⁻¹ * b * M.model.toHom x ∈ piLower n C.unitary.B →
      M.model.toHom u = a * b → ∃ g, M.model.toHom g = a)
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hproj : Continuous B.decomposition.projection) (hI : B.HasStrictLevel) :
    B.SphericalSubrepresentationStatement R := by
  choose rep hrep using hc.1
  obtain ⟨x,hx⟩ := hp (blockReversal P) (C.isMirrorFamily_blockReversal P) (blockLabel_reversal P)
  have ho : M.model.ReversesOpposite x.classOf := by
    apply M.reversesOpposite_of_reverses hb hP hop
    rw [hx]
    exact C.blockReversal_positiveEntry P
  have hpair (d a : B.UnramifiedCharacter) (h : M.ChamberPair P R d a) : B.HasSphericalImage d a := by
    obtain ⟨z,rfl,hz⟩ := h.convergent
    have hdet := M.model.detectsQuotients hX hop θ hθ hfac hlim hproj hB hI rep hrep d x.classOf ho
    have hM := M.model.le_normalizer_opposite hop
    have hd : ∃ e : B.cellRadical z.element × B.intertwiningRadical z ≃ₜ B.borel.U,
        ∀ p, (e p : G) = p.1 * (p.2 : G)⁻¹ := by
      rw [intertwiningRadical_eq_conjInter]
      exact M.model.exists_cellDecomposition hX hop hfac z.element
    obtain ⟨j,hj⟩ := exists_standardOperator z d hlim hd hM
      (M.model.halfModulus_leviConj_mul_radicalModulus_of_inverseTranspose hX hop θ hθ hfac hlim hM z)
      hB hc hz (R.c_ne_zero_inCone hz)
    refine hL _ h.anti d _ ?_ hdet j hj
    intro y hy
    have hy' : B.jacquetWeight (z.translate d) (rep y).classOf = B.jacquetWeight d x.classOf := by
      rwa [hrep]
    simpa only [hrep] using M.hom_out_mem_targetShape hR hb h x (rep y) hx hy'
  apply sphericalSubrepresentationStatement_of_images hB R
  · intro a ha
    obtain ⟨d,h⟩ := M.exists_chamberPair_of_antidominant hR hp a ha
    exact ⟨d,hpair d a h⟩
  · intro d hd
    obtain ⟨a,h⟩ := M.exists_chamberPair_of_dominant hR hp d hd
    exact ⟨a,hpair d a h⟩

end Langlands.BaseChange.Unitary.SimilitudeModel.MatrixChart
