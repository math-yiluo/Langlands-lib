import Langlands.Covering.KazhdanPatterson.KPLeviScalarRay
import Langlands.LinearAlgebra.JordanChevalleyFunctoriality
import Langlands.BaseChange.LeviBlockCentralizer

/-! # The common centralizer of separated primary translates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson

open Langlands.LinearAlgebra GeneralLinear BaseChange _root_.Algebra

variable {F : Type} [Field F] {r n : ℕ} {c : ℤ}

section Perfect
variable [PerfectField F]

private theorem jordan_linear (x : GeneralLinear r F) :
    jordanSemisimplePart x.val.toLin' = (kpSemisimplePart x).val.toLin' := by
  let f := Matrix.toLinAlgEquiv' (n := Fin r) (R := F)
  let s := matrixSemisimplePart x.val
  have hc : Commute x.val s := commute_of_mem_adjoin_self (matrixSemisimplePart_mem_adjoin x.val)
  exact jordanSemisimplePart_eq_of_decomposition (f x.val) (f (x.val - s)) (f s)
    ((isNilpotent_sub_matrixSemisimplePart x.val).map f) (matrixSemisimplePart_isSemisimple x.val)
    ((hc.sub_left (Commute.refl s)).map f) (by rw [← map_add, sub_add_cancel])

theorem kpSemisimplePart_intertwines {a b : ℕ} (x : GeneralLinear a F) (y : GeneralLinear b F)
    (T : Matrix (Fin a) (Fin b) F) (h : x.val * T = T * y.val) :
    (kpSemisimplePart x).val * T = T * (kpSemisimplePart y).val := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, ← jordan_linear, ← jordan_linear]
  apply jordanSemisimplePart_intertwines
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, h]

variable (B : BlockShape r)

/-- The inclusion of the coordinates of one block. -/
def kpBlockColumn (F : Type) [Field F] (i : Fin B.length) : Matrix (Fin r) (Fin (B.size i)) F :=
  (1 : Matrix (Fin r) (Fin r) F).submatrix (Equiv.refl _) (B.index i)

omit [PerfectField F] in
theorem kpBlockColumn_intertwines (x : B.Levi F) (i : Fin B.length) :
    (B.leviEmbedding F x).val * kpBlockColumn B F i = kpBlockColumn B F i * (x i).val := by
  rw [kpBlockColumn, Matrix.mul_submatrix_one]
  ext a b
  obtain ⟨⟨j, d⟩, rfl⟩ := B.indexEquiv.surjective a
  change B.leviEmbedding F x (B.index j d) (B.index i b) = _
  rw [Matrix.mul_apply]
  by_cases he : j = i
  · subst j
    rw [B.leviEmbedding_apply_same]
    change _ = ∑ k, (1 : Matrix (Fin r) (Fin r) F) (B.index i d) (B.index i k) * (x i) k b
    simp [Matrix.one_apply]
  · rw [B.leviEmbedding_apply_ne F x d b he]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    have hne : B.index j d ≠ B.index i k := fun h => he (Sigma.mk.inj_iff.mp (B.indexEquiv.injective h)).1
    exact mul_eq_zero_of_left (Matrix.one_apply_ne hne) _

theorem kpSemisimplePart_levi (x : B.Levi F) :
    kpSemisimplePart (B.leviEmbedding F x) = B.leviEmbedding F (kpLeviSemisimple B x) := by
  apply Units.ext
  ext a b
  obtain ⟨⟨i, d⟩, rfl⟩ := B.indexEquiv.surjective b
  have h := kpSemisimplePart_intertwines _ _ _ (kpBlockColumn_intertwines B x i)
  have he := h.trans (kpBlockColumn_intertwines B (kpLeviSemisimple B x) i).symm
  rw [kpBlockColumn, Matrix.mul_submatrix_one, Matrix.mul_submatrix_one] at he
  exact congrArg (fun A => A a d) he

end Perfect

namespace KPLeviClass
variable (B : BlockShape r) [CharZero F]
local notation "ι" => B.leviEmbedding F

theorem mem_semisimpleCentralizer {x : B.Levi F} {g : GeneralLinear r F}
    (h : g ∈ glCentralizer (ι x)) : g ∈ semisimpleCentralizer B x := by
  rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at h
  change Commute g (ι (kpLeviSemisimple B x))
  rw [← kpSemisimplePart_levi]
  exact Units.ext (commute_of_mem_adjoin_singleton_of_commute (matrixSemisimplePart_mem_adjoin (ι x).val)
    (show Commute g.val (ι x).val from congrArg Units.val h)).eq

theorem Separated.centralizer_le {x : B.Levi F} (hs : Separated B x) :
    glCentralizer (ι x) ≤ B.leviSubgroup F := fun g h => hs g (mem_semisimpleCentralizer B h)

variable [NeZero n]

theorem Separated.centralizer_pow (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hs : Separated B (x ^ n))
    (hx : KPPrimaryLevi B x) : glCentralizer (ι (x ^ n)) = glCentralizer (ι x) := by
  ext g
  constructor
  · intro h
    obtain ⟨l, rfl⟩ := hs.centralizer_le B h
    rw [leviEmbedding_mem_glCentralizer_iff] at h ⊢
    intro i
    have hi := h i
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hi ⊢
    exact ((hx i).commute_of_commute_pow (B.positive i) hζ (h1.block B i) (y := l i) hi).eq
  · rw [map_pow, glCentralizer_eq_centralizer, glCentralizer_eq_centralizer,
      Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
    exact fun h => (show Commute g (ι x) from h).pow_right n |>.eq

theorem Separated.centralizer_translate (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hs : Separated B (x ^ n))
    (hx : KPPrimaryLevi B x) (a : Fin B.length → rootsOfUnity n F) :
    glCentralizer ((ι x) ^ n) = glCentralizer (ι (translate B x a)) := by
  rw [← map_pow, ← translate_pow B x a]
  exact Separated.centralizer_pow B hζ h1 (by rw [translate_pow]; exact hs) (translate_primary B hx a)

theorem Separated.semisimpleCentralizer_pow (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hs : Separated B (x ^ n))
    (hx : KPPrimaryLevi B x) : semisimpleCentralizer B (x ^ n) = semisimpleCentralizer B x := by
  have he : kpLeviSemisimple B (x ^ n) = kpLeviSemisimple B x ^ n :=
    funext fun i => kpSemisimplePart_pow (x i) n
  ext g
  constructor
  · intro h
    obtain ⟨l, rfl⟩ := hs g h
    change Commute (ι l) (ι (kpLeviSemisimple B (x ^ n))) at h
    rw [he] at h
    have hl : Commute l (kpLeviSemisimple B x ^ n) := B.leviEmbedding_injective F (by
      rw [map_mul, map_mul]; exact h.eq)
    exact ((hx.commute_semisimple_pow_iff B hζ h1 l).mp hl).map (ι)
  · unfold semisimpleCentralizer
    rw [he, map_pow]
    exact fun h => Commute.pow_right h n

theorem Separated.semisimpleCentralizer_translate (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n r c) {x : B.Levi F} (hs : Separated B (x ^ n))
    (hx : KPPrimaryLevi B x) (a : Fin B.length → rootsOfUnity n F) :
    semisimpleCentralizer B (x ^ n) = semisimpleCentralizer B (translate B x a) := by
  rw [← translate_pow B x a]
  exact Separated.semisimpleCentralizer_pow B hζ h1 (by rw [translate_pow]; exact hs)
    (translate_primary B hx a)

end KPLeviClass
end Langlands.KazhdanPatterson
