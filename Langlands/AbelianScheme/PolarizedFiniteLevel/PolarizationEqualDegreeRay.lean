import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicFibreCohomologyProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.Degree
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationDoublingDivisionProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationRayPositivityProof

/-! # Equality of proportional polarizations of the same degree -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

private theorem hasConstantDegree_nsmul {K : Type u} [Field K] [IsAlgClosed K]
    {A B : AbelianScheme (Spec (.of K))} {f : A ⟶ B} {g r k : ℕ}
    (hg : A.HasRelativeDimension g) (hf : IsIsogeny f)
    (hr : HasConstantDegree (hom f) r) (hk : 0 < k) :
    HasConstantDegree (hom (k • f)) (k ^ (2 * g) * r) := by
  obtain ⟨L, hL⟩ := GroupScheme.fieldAmpleExistence K A.toGrp A.smooth A.proper
    A.geometricallyConnected
  have hmul := multiplication_isIsogeny_finrank_of_symmetricMultiplication
    GroupScheme.fieldSymmetricMultiplicationPullback A g hg L hL k hk
  have hm : IsIsogeny (k • 𝟙 A) ∧ HasConstantDegree (hom (k • 𝟙 A)) (k ^ (2 * g)) := by
    change GroupScheme.IsIsogeny (groupHom (k • 𝟙 A)) ∧
      ∀ x, (groupHom (k • 𝟙 A)).hom.hom.left.finrank x = k ^ (2 * g)
    rwa [groupHom_nsmul_id_eq_multiplication]
  let : IsFinite (hom (k • 𝟙 A)) := hm.1.1
  let : Flat (hom (k • 𝟙 A)) := hm.1.2.1
  let : IsFinite (hom f) := hf.1
  let : Flat (hom f) := hf.2.1
  let : IsLocallyNoetherian B.X.left := LocallyOfFiniteType.isLocallyNoetherian B.X.hom
  have hc : (k • 𝟙 A) ≫ f = k • f := by rw [Preadditive.nsmul_comp, Category.id_comp]
  rw [← hc, hom_comp]
  exact Langlands.AlgebraicGeometry.finiteFlatConstantRankComposition _ _ _
    (hom (k • 𝟙 A)) (hom f) _ _ hm.2 hr

/-- Two polarizations of equal positive square degree on a
positive-dimensional abelian scheme coincide if they are rationally
proportional. The degree comparison takes place over the given geometric
point, in arbitrary characteristic. -/
theorem DualWitness.eq_of_rational_multiple_of_hasDegreeSquare
    (P : Prerequisites.{u}) {S : Scheme.{u}} [Nonempty S] {A : AbelianScheme S}
    (W : DualWitness A) {g d : ℕ} (hg : A.HasRelativeDimension g) (hgpos : 0 < g) (hd : 0 < d)
    {lam mu : A ⟶ W.dual P} (hlam : W.IsPolarization P lam) (hmu : W.IsPolarization P mu)
    (hdlam : HasDegreeSquare lam d) (hdmu : HasDegreeSquare mu d)
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
    {q : ℚ} (hq : Rationalization.ofHom mu = q • Rationalization.ofHom lam) : mu = lam := by
  have hden : (q.den : ℚ) * q = q.num := by
    rw [mul_comm, Rat.mul_den_eq_num]
  have heq₀ : Rationalization.ofHom ((q.den : ℤ) • mu) =
      Rationalization.ofHom (q.num • lam) := by
    simp only [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, hq, smul_smul, hden]
  obtain ⟨b, hb, hmul⟩ := (Rationalization.ofHom_eq_iff_exists_zsmul_eq _ _).mp heq₀
  have heq : (q.den : ℤ) • mu = q.num • lam := by
    have hzero : b • ((q.den : ℤ) • mu - q.num • lam) = 0 := by
      rw [smul_sub, hmul, sub_self]
    apply nsmul_hom_injective (Int.natAbs_pos.mpr hb)
    simpa only [smul_sub, sub_eq_zero] using natAbs_nsmul_eq_zero.mpr hzero
  have hpos := polarizationRayPositivity P S inferInstance A g hgpos hg W lam mu hlam hmu
    (q.den : ℤ) q.num (Int.natCast_ne_zero.mpr q.den_ne_zero) heq
  have hnum : 0 < q.num := pos_of_mul_pos_right hpos (Int.natCast_nonneg q.den)
  let m := q.num.natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr hnum.ne'
  have hrel : q.den • mu = m • lam := by
    rw [← natCast_zsmul, ← natCast_zsmul, show (m : ℤ) = q.num from
      Int.natAbs_of_nonneg hnum.le]
    exact heq
  let F := baseChange s
  let y := unitSection (F.obj (W.dual P)) (IsLocalRing.closedPoint K)
  have he := congrArg (fun f : A ⟶ W.dual P => F.map f) hrel
  simp only [Functor.map_nsmul] at he
  have hdim := hasRelativeDimension_baseChange A g hg s
  have hrmu := hasConstantDegree_nsmul hdim (hmu.1.baseChange s)
    (hdmu.baseChange hmu.1 s) q.den_pos y
  have hrlam := hasConstantDegree_nsmul hdim (hlam.1.baseChange s)
    (hdlam.baseChange hlam.1 s) hm y
  have hpow : q.den ^ (2 * g) = m ^ (2 * g) :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hd 2)
      (hrmu.symm.trans ((congrArg (fun f => (hom f).finrank y) he).trans hrlam))
  have hmn := (Nat.pow_left_inj (by omega : 2 * g ≠ 0)).mp hpow
  apply nsmul_hom_injective q.den_pos
  exact hrel.trans (by rw [hmn])

#print axioms hasConstantDegree_nsmul
#print axioms DualWitness.eq_of_rational_multiple_of_hasDegreeSquare

end Langlands.AbelianScheme.PolarizedFiniteLevel
