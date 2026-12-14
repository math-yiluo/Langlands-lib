import Langlands.BaseChange.Unitary.PrincipalSeriesBlockReversal
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixInversions

/-! # Weak chambers and strict convergence in matrix coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries StandardLeviShape Langlands.Group.RelativeWeyl

variable {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  {T : TorusCoordinates B} {R : RootData T}

namespace PrincipalSeries.BorelData.UnramifiedCharacter

/-- The reciprocal inducing character, exchanging the two weak chambers. -/
def reciprocal (χ : B.UnramifiedCharacter) : B.UnramifiedCharacter where
  toMonoidHom := χ.toMonoidHom⁻¹
  trivial_on_level := by
    intro t ht
    have he : χ.toMonoidHom t = 1 := χ.trivial_on_level ht
    rw [MonoidHom.mem_ker, MonoidHom.inv_apply, he, inv_one]

theorem mu_reciprocal (χ : B.UnramifiedCharacter) (τ : T.Lattice) :
    T.mu χ.reciprocal τ = -T.mu χ τ := by
  simp only [TorusCoordinates.mu, reciprocal, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    norm_inv, Real.log_inv, neg_div]

end PrincipalSeries.BorelData.UnramifiedCharacter

namespace SimilitudeModel.MatrixChart

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n} (M : C.MatrixChart B)
  {P : Option (StandardLeviShape C.unitary)}

theorem lambda_translate (R : RootData T) (x : B.WeylRepresentative)
    (χ : B.UnramifiedCharacter) (w : C.unitary.W) (i : Fin n) :
    M.lambda T (x.translate χ) (w,i) = M.lambda T χ (w,(M.model.weylPerm x.classOf w)⁻¹ i) := by
  change Real.log ‖(χ.toMonoidHom (torusAction B.borel.M x.classOf⁻¹
    (T.atUniformizer (M.basisVector T (w,i)))) : ℂ)‖ / Real.log (T.q : ℝ) = _
  rw [← T.mu_toAdd_valuation, R.valuation_equivariant, TorusCoordinates.atUniformizer,
    T.valuation_uniformizer, M.action_basisVector T R, M.weylIndexPerm_apply, M.weylPerm_inv]
  rfl

theorem lambda_le_of_dominant (hR : C.HasMatrixRootData T R M.incl P)
    (χ : B.UnramifiedCharacter) (hχ : R.IsDominant χ) (e : C.MatrixEntry)
    (he : C.IsPositiveEntry P e) :
    M.lambda T χ (e.1,e.2.1) ≤ M.lambda T χ (e.1,e.2.2) := by
  have ha : R.IsAntidominant χ.reciprocal := by
    intro i hi
    rw [χ.mu_reciprocal]
    exact neg_nonneg.mpr (hχ i hi)
  have := M.lambda_le_of_isPositiveEntry T R hR χ.reciprocal ha he
  rwa [lambda, lambda, χ.mu_reciprocal, χ.mu_reciprocal, neg_le_neg_iff] at this

private theorem root_square_sum_pos [Fintype C.unitary.W] (R : RootData T)
    {i : Fin R.count} {e : C.MatrixEntry} (he : C.IsRootEntry P e)
    (hi : R.root i = M.entryWeightHom T e) :
    0 < ∑ z, ((R.root i (M.basisVector T z) : ℤ) : ℝ) ^ 2 := by
  classical
  let z := (e.1, e.2.1)
  have hz : z ∈ C.entryPositivePart e := (C.mem_entryPositivePart e z).mpr
    (.inl ⟨rfl, fun h => he.2 (.inl h)⟩)
  have hp := Multiset.count_pos.mpr hz
  rw [← M.toNat_entryWeightHom_basisVector T e he.1.1.ne z, ← hi] at hp
  have hpos : 0 < R.root i (M.basisVector T z) := by omega
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨z, Finset.mem_univ _,
    sq_pos_of_pos (by exact_mod_cast hpos)⟩

private theorem parameter_identity [Fintype C.unitary.W] (R : RootData T)
    (χ : B.UnramifiedCharacter) {i : Fin R.count} {e : C.MatrixEntry}
    (hi : R.root i = M.entryWeightHom T e) :
    2 * (2 * (M.lambda T χ (e.1,e.2.1) - M.lambda T χ (e.1,e.2.2))) =
      T.mu χ (R.coroot i) * ∑ z, ((R.root i (M.basisVector T z) : ℤ) : ℝ) ^ 2 := by
  have he : ⇑(R.root i) = C.entryWeight T M.incl e := by rw [hi]; rfl
  rw [← M.two_mul_rootPairing T R, he, M.rootPairing_entryWeight]

theorem isAntidominant_of_level (hR : C.HasMatrixRootData T R M.incl P)
    (χ : B.UnramifiedCharacter) (hχ : IsLevelParameter P (M.lambda T χ)) :
    R.IsAntidominant χ := by
  classical
  let _ : Fintype C.unitary.W := Fintype.ofFinite _
  intro i _
  obtain ⟨e,he,hi⟩ := M.exists_rootEntry R hR i
  obtain ⟨hl,hb⟩ := (C.isPositiveEntry_iff_blockLabel P e).mp he.1
  have hd := hχ.antitone e.1 e.2.1 e.2.2 hl.le hb
  apply nonneg_of_mul_nonneg_left _ (M.root_square_sum_pos R he hi)
  rw [← M.parameter_identity R χ hi]
  linarith

theorem inConvergenceCone_of_strict (hR : C.HasMatrixRootData T R M.incl P)
    (χ : B.UnramifiedCharacter) (x : B.W)
    (hx : ∀ e : C.MatrixEntry, C.IsPositiveEntry P e →
      M.model.weylPerm x e.1 e.2.2 < M.model.weylPerm x e.1 e.2.1 →
      M.lambda T χ (e.1,e.2.1) < M.lambda T χ (e.1,e.2.2)) :
    R.InConvergenceCone χ x := by
  classical
  let _ : Fintype C.unitary.W := Fintype.ofFinite _
  intro i hix
  obtain ⟨e,he,hi⟩ := M.exists_rootEntry R hR i
  have hd := hx e he.1 ((M.mem_inversions_iff hR hi x).mp hix)
  rw [RootData.z, T.norm_atUniformizer]
  apply Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast T.one_lt_q)
  apply neg_of_mul_neg_left _ (M.root_square_sum_pos R he hi).le
  rw [← M.parameter_identity R χ hi]
  linarith

end SimilitudeModel.MatrixChart

end Langlands.BaseChange.Unitary
