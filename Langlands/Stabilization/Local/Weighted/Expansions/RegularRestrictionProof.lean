import Langlands.Stabilization.Local.Weighted.Expansions.RegularRestriction
import Langlands.Stabilization.Local.Weighted.EndoscopicIndexProof
import Langlands.Stabilization.Local.Weighted.WeightedQuotientProof
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof

/-! # Restriction of the endoscopic integral on strongly regular support -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace RegularRestriction

/-- MW II.1.12(2) gives the inverse order of the kernel in torus coordinates. -/
private theorem factor {m g : ℕ} (P : CenterPresentation m g) (hg : g ≠ 0)
    {ell : Prop} (he : ell) : endoscopicFactor ell m g = (Nat.card P.kernel : ℂ)⁻¹ := by
  have h := (endoscopicIndexLaws.2.2.2 P.T P.M P.M' P.G P.G' P.le P.le' P.onto).2.2.2
  rw [P.levi, P.ambient] at h
  rw [show ell = True from eq_true he]
  exact h hg

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M H R : SourceSpace F}
  {t : LocalTriplet X} {u : LocalTriplet H} {L : SourceLevi X M} {K : SourceLevi H R}
  {e : LocalWeightedDatum M (WeilAt F)} {e' : LocalWeightedDatum R (WeilAt F)}
  {A : AmbientTransfers X e} {B : AmbientTransfers H e'} {S : A.Rows} {T : B.Rows}
  {res : H.tests.Q →ₗ[ℂ] X.tests.Q} {resM : R.tests.Q →ₗ[ℂ] M.tests.Q}

private theorem weights (P : ParameterRestriction A B S T res resM) (j : A.E.K) :
    matrixEndoscopicFactor e.datum (A.E.entry j).datum =
      matrixEndoscopicFactor e'.datum (B.E.entry (P.index j)).datum := by
  unfold matrixEndoscopicFactor
  refine (factor (P.centers j).left (A.E.nonzero j) (A.E.elliptic j)).trans ?_
  rw [Nat.card_congr (P.centers j).kernel.toEquiv]
  exact (factor (P.centers j).right (B.E.nonzero _) (B.E.elliptic _)).symm

/-- On the stable geometric subspace the chosen extensions give the original rows. -/
private theorem eval_individual (A : AmbientTransfers X e) (S : A.Rows)
    (v : stableGeom e.Y) (f : X.tests.Q) :
    A.individual S v.val f = ∑ j, matrixEndoscopicFactor e.datum (A.E.entry j).datum *
      S j v ((A.E.entry j).transfer f) := by
  have he (j : A.E.K) : (S j).exists_extend.choose v.val = S j v :=
    LinearMap.congr_fun (S j).exists_extend.choose_spec v
  simp only [AmbientTransfers.individual, endoscopicWeighted, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun w : Dist (A.E.target j).Y.tests =>
    matrixEndoscopicFactor e.datum (A.E.entry j).datum * w ((A.E.entry j).transfer f)) (he j)

set_option maxHeartbeats 900000 in
/-- Compare the sums of III.2.9(1) on a good input for one Levi datum. -/
private theorem compare_individual (P : ParameterRestriction A B S T res resM)
    (v : stableGeom e.Y) (hv : v ∈ P.good) (f : H.tests.Q) :
    A.individual S v.val (res f) = B.individual T (P.push v).val f := by
  refine (eval_individual A S v (res f)).trans (Eq.trans ?_ (eval_individual B T (P.push v) f).symm)
  refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp P.index _)
  intro j _
  exact congrArg₂ (· * ·) (weights P j)
    ((congrArg (S j v) (P.square j f)).trans
      (P.stable j v hv ((B.E.entry (P.index j)).transfer f)))

/-- Evaluate the descended integral on a transfer supported at one Levi index. -/
private theorem single (C : ComparisonInputs t L) (i : C.E.Idx)
    (v : stableGeom (C.E.levi i).Y) :
    C.E.integral C.stable ((C.E.levi i).transfer.dualMap v.val) =
      (C.E.ambient i).individual (C.stable i) v.val := by
  classical
  let E := fun j => (C.E.levi j).entry
  let U := fun j => stableGeom (C.E.levi j).Y
  let I := fun j => (C.E.ambient j).individual (C.stable j)
  have he : C.E.transfer (Pi.single i v) = (C.E.levi i).transfer.dualMap v.val :=
    weightedFamilySum_single E U (fun j => (C.E.levi j).transfer.dualMap) i v
  rw [← he]
  exact (endoscopicIntegral_transfer E U I C.descends _).trans (weightedFamilySum_single E U I i v)

variable {C : ComparisonInputs t L} {Y : ComparisonInputs u K}

/-- The two composites agree on the span of the good transfers, hence on regular inputs. -/
private theorem endoscopic (D : RegularRestriction C Y) (v : Dist M.tests)
    (hv : v ∈ regularGeom L) (f : H.tests.Q) :
    C.E.integral C.stable v (D.res f) = Y.E.integral Y.stable (D.resM.dualMap v) f := by
  let lhs := D.res.dualMap.comp (C.E.integral C.stable)
  let rhs := (Y.E.integral Y.stable).comp D.resM.dualMap
  have hle : regularGeom L ≤ LinearMap.ker (lhs - rhs) := by
    refine D.span.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, d, hd, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    apply LinearMap.ext
    intro g
    change C.E.integral C.stable ((C.E.levi i).transfer.dualMap d.val) (D.res g) =
      Y.E.integral Y.stable (D.resM.dualMap ((C.E.levi i).transfer.dualMap d.val)) g
    rw [single C i d, ← (D.params i).transfer d hd, single Y (D.index i) ((D.params i).push d)]
    exact compare_individual (D.params i) d hd g
  have eq : lhs v = rhs v := sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hv))
  exact LinearMap.congr_fun eq f

/-- Lift tests after passing from measured agreement to equality of distributions. -/
private theorem descend (D : RegularRestriction C Y) (h : EndoscopicWeightedIdentityRegular Y) :
    EndoscopicWeightedIdentityRegular C := by
  refine (((sourceStabilityLaws M X).2.2 _ _).1 _).mpr ?_
  intro v hv
  apply LinearMap.ext
  intro g
  obtain ⟨f, rfl⟩ := D.lift g
  have hu := (((sourceStabilityLaws R H).2.2 _ _).1 _).mp h _ (D.regular v hv)
  rw [endoscopic D v hv f, D.ordinary v hv f, hu]

end RegularRestriction

/-- Reindex the restricted sums and descend regular comparison along the
surjective map on tests. -/
theorem regularRestriction : RegularRestrictionStatement := by
  intro F _ _ _ _ _ X M t L C
  constructor
  · intro H R u K B D
    exact ⟨fun i j => RegularRestriction.weights (D.params i) j,
      RegularRestriction.endoscopic D, RegularRestriction.descend D⟩
  · rintro ⟨H, R, u, K, B, _, _, _, ⟨D⟩, h⟩
    exact RegularRestriction.descend D h

end Langlands.Stabilization.Local.Weighted.Expansions
