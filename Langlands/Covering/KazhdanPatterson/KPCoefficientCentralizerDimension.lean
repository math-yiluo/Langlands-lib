import Langlands.Covering.KazhdanPatterson.KPLeviUnipotentIndex
import Langlands.Covering.KazhdanPatterson.KPLeviPowerSupport
import Langlands.Group.GL.DeterminantNormDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The dimension drop for proper coefficient centralizers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape scalar)
open Global Module KPLeviClass NumberField
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {r n : ℕ} {c : ℤ} (B : BlockShape r)

section Algebra
variable {F : Type} [Field F] [CharZero F]
local notation "M" => Matrix (Fin r) (Fin r) F

/-- The rational matrix algebra cut out by the Levi and the centralizer of the
semisimple part. The first set of commutation equations enforces the block shape. -/
def kpCoefficientAlgebra (x : B.Levi F) : Subalgebra F M :=
  Subalgebra.centralizer F (Set.range (fun a => (B.blockScalar F a).val) ∪
    {(B.leviEmbedding F (kpLeviSemisimple B x)).val})

theorem mem_kpCoefficientAlgebra (x : B.Levi F) (g : GeneralLinear r F) :
    g.val ∈ kpCoefficientAlgebra B x ↔ g ∈ B.leviSubgroup F ∧
      Commute g (B.leviEmbedding F (kpLeviSemisimple B x)) := by
  rw [kpCoefficientAlgebra, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h
    exact ⟨mem_levi_of_commute_blockScalar B (isUnit_iff_ne_zero.mpr (by norm_num))
      (fun a => Units.ext (h _ (Or.inl ⟨a, rfl⟩))),
      Units.ext (h _ (Or.inr rfl)).symm⟩
  · rintro ⟨hg, hc⟩ _ (⟨a, rfl⟩ | rfl)
    · exact congrArg Units.val (blockScalar_commute_of_mem_levi B hg a).eq
    · exact congrArg Units.val hc.symm.eq

omit [CharZero F] in
private theorem embedded_const (z : Fˣ) :
    B.blockScalar F (fun _ => z) = scalar z := by
  apply Units.ext
  rw [B.coe_blockScalar, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]

omit [CharZero F] in
private theorem block_const_of_central {a : Fin B.length → Fˣ}
    (h : B.blockScalar F a ∈ Subgroup.center (GeneralLinear r F)) :
    ∃ z, ∀ i, a i = z := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨z, hz⟩ := h
  refine ⟨z, fun i => GeneralLinear.scalar_injective (B.positive i) ?_⟩
  exact congrFun (B.leviEmbedding_injective F
    (show B.blockScalar F a = B.blockScalar F (fun _ => z) by rw [embedded_const, hz])) i

/-- The centralizer algebra fills the ambient matrix space precisely for a
single block with scalar semisimple part. -/
theorem kpCoefficientAlgebra_top_iff (hr : 0 < r) (x : B.Levi F) :
    (kpCoefficientAlgebra B x).toSubmodule = ⊤ ↔ B.length = 1 ∧
      ∃ z : Fˣ, kpLeviSemisimple B x = B.blockScalarLevi F (fun _ => z) := by
  constructor
  · intro h
    have hg (g : GeneralLinear r F) := (mem_kpCoefficientAlgebra B x g).mp
      (show g.val ∈ (kpCoefficientAlgebra B x).toSubmodule by rw [h]; exact Submodule.mem_top)
    constructor
    · let i := (B.indexEquiv.symm ⟨0, hr⟩).1
      have hi := i.isLt
      by_contra hb
      let j : Fin B.length := ⟨1, by omega⟩
      let k : Fin B.length := ⟨0, by omega⟩
      let a : Fin B.length → Fˣ := fun l => if l = j then -1 else 1
      obtain ⟨z, hz⟩ := block_const_of_central B (a := a) (Subgroup.mem_center_iff.mpr
        fun g => (blockScalar_commute_of_mem_levi B (hg g).1 a).symm.eq)
      have hjk : k ≠ j := by simp [k, j]
      have he : (-1 : Fˣ) = 1 := by simpa [a, hjk] using (hz j).trans (hz k).symm
      have he' : (-1 : F) = 1 := congrArg Units.val he
      norm_num at he'
    · have hc : B.leviEmbedding F (kpLeviSemisimple B x) ∈ Subgroup.center (GeneralLinear r F) :=
        Subgroup.mem_center_iff.mpr fun g => (hg g).2.eq
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
      obtain ⟨z, hz⟩ := hc
      exact ⟨z, B.leviEmbedding_injective F (hz.symm.trans (embedded_const B z).symm)⟩
  · rintro ⟨hb, z, hz⟩
    apply top_unique
    intro m _
    change m ∈ kpCoefficientAlgebra B x
    rw [kpCoefficientAlgebra, Subalgebra.mem_centralizer_iff, hz]
    have hs (t : Fˣ) : (B.blockScalar F (fun _ => t)).val * m = m * (B.blockScalar F (fun _ => t)).val := by
      rw [embedded_const, scalar, Matrix.GeneralLinearGroup.coe_scalar]
      exact Matrix.scalar_comm t.val (Commute.all _) m
    rintro _ (⟨a, rfl⟩ | rfl)
    · let i : Fin B.length := ⟨0, by omega⟩
      have ha : a = fun _ => a i := funext fun j => congrArg a (Fin.ext (by omega))
      rw [ha]
      exact hs _
    · exact hs _

/-- In every other case the finite dimension drops strictly. -/
theorem kpCoefficientAlgebra_finrank_lt (hr : 0 < r) (x : B.Levi F)
    (hp : ¬(B.length = 1 ∧ ∃ z : Fˣ, kpLeviSemisimple B x = B.blockScalarLevi F (fun _ => z))) :
    finrank F (kpCoefficientAlgebra B x) < r ^ 2 := by
  have h := Submodule.finrank_lt_finrank_of_lt
    (lt_top_iff_ne_top.mpr (mt (kpCoefficientAlgebra_top_iff B hr x).mp hp))
  rw [finrank_top, finrank_matrix, finrank_self, Fintype.card_fin, mul_one, ← sq] at h
  exact h

end Algebra

variable {K : Type} [Field K] [NumberField K]

/-- Rational invertible matrices in this algebra give exactly the rational
points lying in the norm-one adelic coefficient centralizer. -/
theorem kpLeviCoefficientCentralizer_mem_rational (x : B.Levi K) (g : GeneralLinear r K) :
    AdelicGL.rational K r g ∈ kpLeviCoefficientCentralizer B x ↔ g.val ∈ kpCoefficientAlgebra B x := by
  rw [mem_kpCoefficientAlgebra, kpLeviCoefficientCentralizer, Subgroup.mem_inf,
    Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul, (AdelicGL.rational_injective K r).eq_iff]
  refine and_congr ⟨fun hg => ?_, ?_⟩ Iff.rfl
  · apply (CuspidalSupport.levi_mem_iff B g).mpr
    intro i j hij
    have h := (CuspidalSupport.levi_mem_iff B _).mp (kpLeviNormOne_le B K hg) i j hij
    exact (algebraMap K (NumberField.AdeleRing (𝓞 K) K)).injective
      (h.trans (map_zero _).symm)
  · rintro ⟨u, rfl⟩
    exact kpLeviNormOne_rational B K u

namespace KPTraceCoverData.CoefficientDescent
variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ r c}
  {B} {S : Set (KTheory.NumberFieldPlace K)} {a b : KPLeviClass B K → ℂ}
  (D : C.CoefficientDescent B S a b)

/-- The induction step for primary coefficients assuming the unipotent comparison
in smaller centralizers and at nonidentity unipotents of the ambient group. -/
theorem compare_of_smaller (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hu : B.length = 1 → ∀ i : unipotentIndex B K, a i.val = b i.val)
    (hind : ∀ x, CoefficientSupport B S x → unipotentOrbit B x ≠ {1} →
      finrank K (kpCoefficientAlgebra B x) < r ^ 2 →
      let H := kpLeviCoefficientCentralizer B x
      D.u H (unipotentOrbit B x) = D.v (H.comap (kpNumberFieldAdelicProjection C.datum))
        (unipotentOrbit B x))
    {x : B.Levi K} (hx : KPPrimaryLevi B x) :
    a (KPLeviClass.mk B x) = b (KPLeviClass.mk B (x ^ n)) := by
  apply D.compare hr h1 _ hx
  exact D.nontrivialComparison_of_unipotent hr h1 hu fun y hy ho hp =>
    hind y hy ho (kpCoefficientAlgebra_finrank_lt B (by omega) y hp)

end KPTraceCoverData.CoefficientDescent
end Langlands.KazhdanPatterson
