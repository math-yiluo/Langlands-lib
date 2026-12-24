import Langlands.Endoscopy.Weighted.AssociatedExponential
import Langlands.Endoscopy.Weighted.AdjointCurveInduction
import Langlands.Endoscopy.Weighted.RegularCurveAdRigidityProof

/-! # Additive exponential curves for contracted Lie vectors -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie Polynomial

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

open ContractedAdNilpotence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}

private theorem polynomial_translate {f : K → Lie.AffinePoints G K}
    (hf : IsPolynomialCurve f) (P : K[X]) :
    IsPolynomialCurve (fun a => f (Polynomial.aeval a P)) := by
  obtain ⟨q, hq⟩ := hf
  refine ⟨Lie.affineMap G (Polynomial.aeval P) q, ?_⟩
  intro a
  rw [← Lie.affineMap_comp, ← Polynomial.aeval_algHom, hq]

private theorem additive [IsAlgClosed K] [IsAffineHom G.X.hom] (hG : IsConnectedReductive G)
    (hp : 3 < ringChar K) {f : K → Lie.AffinePoints G K}
    (hf : IsPolynomialCurve f) (h0 : f 0 = 1)
    (he : ∀ a b, adjoint G K (f (a+b)) = adjoint G K (f a) * adjoint G K (f b)) :
    IsAdditiveCurve f := by
  refine ⟨hf, ?_⟩
  intro a b
  have h₁ : IsPolynomialCurve (fun t => f (t+b)) := by
    have heval (t : K) : Polynomial.aeval t (Polynomial.X + Polynomial.C b : K[X]) = t+b := by
      rw [map_add, Polynomial.aeval_X, Polynomial.aeval_C]
      rfl
    have eqf : (fun t : K => f (Polynomial.aeval t (Polynomial.X + Polynomial.C b : K[X]))) =
        fun t => f (t+b) := funext fun t => congrArg f (heval t)
    rw [← eqf]
    exact polynomial_translate hf (Polynomial.X + Polynomial.C b)
  have h₂ : IsPolynomialCurve (fun t => f t * f b) := by
    have hc : IsPolynomialCurve (fun _ => f b) := by
      simpa using polynomial_translate hf (Polynomial.C b)
    obtain ⟨q, hq⟩ := hf
    obtain ⟨r, hr⟩ := hc
    exact ⟨q*r, fun t => by rw [map_mul, hq, hr]⟩
  exact congrFun (regularCurveAdRigidity K G hG hp _ _ h₁ h₂
    (by simp only [zero_add, h0, one_mul])
    (fun t => (he t b).trans (map_mul (adjoint G K) (f t) (f b)).symm)) a

variable [IsAffineHom G.X.hom]

/-- Choose a positive system adapted to the contracting cocharacter and
transport the rank bound to its principal grading. -/
private theorem adapted [IsAlgClosed K] (hG : IsConnectedReductive G) {N : ℕ}
    (hN : WaldspurgerGood N (ringChar K)) (hrank : splitRank G ≤ (N : ℕ∞))
    (ν : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G) {X : Additive (lieKernel G K)}
    (hX : X ∈ Geometry.Building.cocharacterPositiveLie ν) :
    ∃ q : SplitPinning G, X ∈ principalFiltration q 1 ∧
      2 * (Ngo.coxeterBound q.base - 1) < ringChar K := by
  classical
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨A, a, ha, ν', hν', -⟩ := exists_maximalSplitTorus_through_cocharacter ν
  have hT : IsSplitTorus A.toGrp := ha.1.1
  have hmax : IsMaximalTorus a := ha.isMaximalTorus (toriAreSplit_of_isSepClosed K)
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence K G hG A hT a hmax
  let : Fintype J := Fintype.ofFinite J
  let : P.IsReduced := hred
  let lam : cocharacterLattice A := Additive.ofMul ν'
  let F := LinearAlgebra.RootDatumCoweightFace.coweightFace P lam
  have hdom := LinearAlgebra.RootDatumFaceHeight.face_dominant F
  let q : SplitPinning G :=
    { isConnectedReductive := hG
      torus := A
      inclusion := a
      isSplitTorus := hT
      isMaximalTorus := hmax
      rootIndex := J
      rootDatum := P
      isRootDatum := hP
      isReduced := hred
      base := F.base
      pinning := RootPinning.ofRootLines a P hP F.base (splitRootLieLine K G hG A hT a hmax) }
  have hX' : X ∈ principalFiltration q 1 := by
    refine cocharacterPositiveLie_le_principalFiltration q lam hdom ?_
    have h : CommGroupScheme.groupHom lam ≫ a = ν := hν'
    change X ∈ Geometry.Building.cocharacterPositiveLie (CommGroupScheme.groupHom lam ≫ a)
    rw [h]
    exact hX
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  have := hI
  have hcard : (Nat.card I : ℕ∞) ≤ N := (ha.1.card_le_splitRank I e).trans hrank
  have hn : Nat.card I ≤ N := by exact_mod_cast hcard
  let eC : A ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let eL : characterLattice A ≃+ (I → ℤ) :=
    (characterLattice.congr eC).trans (splitTorus.characterLatticeEquiv K I)
  let f : characterLattice A ≃ₗ[ℤ] (Fin (Nat.card I) → ℤ) :=
    eL.toIntLinearEquiv.trans (LinearEquiv.funCongrLeft ℤ ℤ (Finite.equivFin I).symm)
  have h3 : 3 * (Ngo.coxeterBound q.base - 1) < ringChar K :=
    three_mul_coxeterBound_lt hN P F.base hn f
  exact ⟨q, hX', by omega⟩

/-- A tangent contracted by a cocharacter admits a polynomial additive curve
whose adjoint action is the truncated exponential of its inner derivation. -/
theorem adjointExponentialExistence : AdjointExponentialExistenceStatement.{u} := by
  intro K _ _ H _ hH N hN hp hrank X hX
  obtain ⟨ν, hν⟩ := hX
  obtain ⟨q, hq, hbound⟩ := adapted hH hN hrank ν hν
  obtain ⟨f, hf, h0, he, hseries⟩ := AdjointCurve.curve q X hq hbound
  exact ⟨f, additive hH hp hf h0 he, hseries⟩

end Langlands.Endoscopy.Weighted.GradedNilpotent
