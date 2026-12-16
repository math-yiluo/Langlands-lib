import Langlands.Covering.KazhdanPatterson.KPRegularRadical
import Mathlib.RingTheory.Artinian.Module

/-! # Residue field blocks for the adjusted commutator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.KazhdanPatterson

open BaseChange Module JacquetLanglands
open GeneralLinear (BlockShape)
open scoped Classical
attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal

variable {F R A : Type} [Field F] [CommRing R] [CommGroup A] {H : Fˣ →* Fˣ →* A}
  {r : ℕ}

/-- Evaluation of a unit in a residue field. -/
def kpResidueUnit (m : MaximalSpectrum R) : Rˣ →* (R ⧸ m.asIdeal)ˣ :=
  Units.map (Ideal.Quotient.mk m.asIdeal).toMonoidHom

private theorem residue_equiv (R V : Type) [CommRing R] [IsArtinianRing R] [IsReduced R]
    [AddCommGroup V] [Module R V] [Module.Finite R V] :
    ∃ (k : ℕ) (m : Fin k → MaximalSpectrum R), Nonempty (V ≃ₗ[R] ∀ i, R ⧸ (m i).asIdeal) := by
  let : IsSemisimpleRing R := IsArtinianRing.isSemisimpleRing_of_isReduced R
  obtain ⟨k, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R V
  have h (i : Fin k) : ∃ m : MaximalSpectrum R, Nonempty (S i ≃ₗ[R] R ⧸ m.asIdeal) := by
    obtain ⟨I, hI, h⟩ := isSimpleModule_iff_quot_maximal.mp (hS i)
    exact ⟨⟨I, hI⟩, h⟩
  choose m hm using h
  exact ⟨k, m, ⟨e.trans (DFinsupp.linearEquivFunOnFintype.trans
    (LinearEquiv.piCongrRight fun i => (hm i).some))⟩⟩

variable [Algebra F R] [FiniteDimensional F R] [IsReduced R]

private theorem residue_coordinates (ρ : R →ₐ[F] Matrix (Fin r) (Fin r) F) :
    ∃ (k : ℕ) (m : Fin k → MaximalSpectrum R)
      (e : (Fin r → F) ≃ₗ[F] ∀ i, R ⧸ (m i).asIdeal),
      ∀ (u : R) (v : Fin r → F) (i : Fin k),
        e (Matrix.toLin' (ρ u) v) i = Ideal.Quotient.mk (m i).asIdeal u * e v i := by
  let V := Fin r → F
  let φ : R →ₐ[F] End F V := Matrix.toLinAlgEquiv'.toAlgHom.comp ρ
  let : Module R V := Module.compHom V φ.toRingHom
  let : IsScalarTower F R V := by
    constructor
    intro a b v
    change φ (a • b) v = a • φ b v
    rw [map_smul, LinearMap.smul_apply]
  let : Module.Finite R V := Module.Finite.of_restrictScalars_finite F R V
  let : IsArtinianRing R := .of_finite F R
  obtain ⟨k, m, ⟨e⟩⟩ := residue_equiv R V
  exact ⟨k, m, e.restrictScalars F, fun u v i => congrFun (map_smul e u v) i⟩

/-- A representation of a finite reduced algebra is simultaneously conjugate
to a list of residue field multiplication representations, allowing repeats. -/
theorem exists_kpResidueBlocks (ρ : R →ₐ[F] Matrix (Fin r) (Fin r) F) :
    ∃ (B : BlockShape r) (m : Fin B.length → MaximalSpectrum R)
      (c : ∀ i, Basis (Fin (B.size i)) F (R ⧸ (m i).asIdeal)) (z : GeneralLinear r F),
      ∀ u : Rˣ, z * Units.map ρ.toMonoidHom u * z⁻¹ =
        B.leviEmbedding F (fun i => multiplicationMatrix (c i) (kpResidueUnit (m i) u)) := by
  obtain ⟨k, m, e, he⟩ := residue_coordinates ρ
  let E (i : Fin k) := R ⧸ (m i).asIdeal
  have hsum : ∑ i, finrank F (E i) = r := by
    rw [← finrank_pi_fintype, ← e.finrank_eq]
    simp
  let B : BlockShape r := ⟨k, fun i => finrank F (E i), fun _ => finrank_pos, hsum⟩
  let c (i : Fin k) : Basis (Fin (B.size i)) F (E i) := Module.finBasis F (E i)
  let b := Pi.basisFun F (Fin r)
  let d := ((Pi.basis c).reindex B.indexEquiv).map e.symm
  let z : GeneralLinear r F :=
    ⟨d.toMatrix b, b.toMatrix d, d.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip d⟩
  refine ⟨B, m, c, z, fun u => Units.ext ?_⟩
  change d.toMatrix b * ρ (u : R) * b.toMatrix d = _
  have hm : d.toMatrix b * ρ (u : R) * b.toMatrix d =
      LinearMap.toMatrix d d (Matrix.toLin' (ρ u)) := by
    calc
      _ = d.toMatrix b * LinearMap.toMatrix b b (Matrix.toLin' (ρ u)) * b.toMatrix d := by
        rw [show LinearMap.toMatrix b b (Matrix.toLin' (ρ u)) = ρ u from
          LinearMap.toMatrix'_toLin' _]
      _ = _ := by simp
  rw [hm]
  apply Matrix.ext
  intro p q
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective p
  obtain ⟨⟨j, l⟩, rfl⟩ := B.indexEquiv.surjective q
  rw [LinearMap.toMatrix_apply, Basis.map_repr, Basis.map_apply,
    LinearEquiv.trans_apply, Basis.repr_reindex_apply, Basis.reindex_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Pi.basis_repr, Pi.basis_apply]
  change (c i).repr (e (Matrix.toLin' (ρ u) (e.symm (Pi.single j (c j l)))) i) a = _
  rw [he, LinearEquiv.apply_symm_apply]
  let x (i : Fin k) := kpResidueUnit (m i) u
  by_cases hij : i = j
  · subst j
    rw [Pi.single_eq_same]
    refine Eq.trans ?_ (B.leviEmbedding_apply_same F
      (fun i => multiplicationMatrix (c i) (x i)) i a l).symm
    exact (Algebra.leftMulMatrix_eq_repr_mul (c i) (x i : E i) a l).symm
  · rw [Pi.single_eq_of_ne hij, mul_zero, map_zero, Finsupp.zero_apply]
    exact (B.leviEmbedding_apply_ne F (fun i => multiplicationMatrix (c i) (x i)) a l hij).symm

/-- Compute the adjusted commutator by the residue fields, with one factor
for each occurrence. The same list detects equality in the representation. -/
theorem KPCommutatorData.adjusted_residues (D : KPCommutatorData H) (hr : 0 < r)
    (ρ : R →ₐ[F] Matrix (Fin r) (Fin r) F) :
    ∃ (k : ℕ) (m : Fin k → MaximalSpectrum R), k ≤ r ∧
      (∀ u v : Rˣ, D.adjusted (Units.map ρ.toMonoidHom u) (Units.map ρ.toMonoidHom v) =
        ∏ i, D.fieldPairing (R ⧸ (m i).asIdeal) (kpResidueUnit (m i) u) (kpResidueUnit (m i) v)) ∧
      (∀ u v : Rˣ, (∀ i, kpResidueUnit (m i) u = kpResidueUnit (m i) v) →
        Units.map ρ.toMonoidHom u = Units.map ρ.toMonoidHom v) := by
  obtain ⟨B, m, c, z, hz⟩ := exists_kpResidueBlocks ρ
  refine ⟨B.length, m, B.length_le, ?_, ?_⟩
  · intro u v
    rw [← D.conj z ((Commute.all u v).map (Units.map ρ.toMonoidHom)), hz, hz, D.blocks hr]
    exact Finset.prod_congr rfl fun i _ => (D.fieldPairing_apply (c i) _ _).symm
  intro u v h
  apply (MulAut.conj z).injective
  rw [MulAut.conj_apply, MulAut.conj_apply, hz, hz]
  exact congrArg (B.leviEmbedding F) (funext fun i => congrArg (multiplicationMatrix (c i)) (h i))

end Langlands.KazhdanPatterson
