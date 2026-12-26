import Langlands.Endoscopy.Generic.EvenOrbitOpen
import Langlands.Endoscopy.Generic.EvenRegularRankProof
import Langlands.Endoscopy.Generic.RegularFiber

/-! # The determinant-one condition near the identity -/

open scoped Topology _root_.Matrix
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal Filter

theorem evenOrbitOpen : EvenOrbitOpenStatement := by
  intro F _ _ _ _ _ m d G
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  let := evenAdjoint m d
  have hb := EvenLowerRank.gram_unit m d
  refine regularFiber F G (lieSpace m d) Matrix.transpose (gram m d) (2*m) hb
    continuous_id.matrix_transpose Matrix.transpose_one Matrix.transpose_mul
    Matrix.transpose_transpose (.inl (EvenLowerRank.gram_symm m d)) (fun x => x.property)
    ?_ (fun _ _ => rfl) (by simp [Index,Half,two_mul]; omega)
    (fun x hx => (evenRegularRank F m d x hx).1)
  have hdet : Tendsto (fun u : (Matrix (Index m) (Index m) F)ˣ => u.val.det) (𝓝 1) (𝓝 1) := by
    simpa only [Units.val_one, Matrix.det_one] using! (Units.continuous_val.matrix_det.tendsto
      (1 : (Matrix (Index m) (Index m) F)ˣ))
  filter_upwards [hdet.eventually ((isOpen_ne_fun continuous_id continuous_const).eventually_mem
    (show (1 : F) ≠ -1 by norm_num))] with u hu hi
  refine ⟨hi,?_⟩
  have he := congrArg Matrix.det hi
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at he
  have hs : u.val.det ^ 2 = 1 := by
    apply ((Matrix.isUnit_iff_isUnit_det _).mp hb).mul_left_inj.mp
    rw [one_mul, sq, mul_assoc, mul_comm _ (gram m d).det, ← mul_assoc]
    exact he
  exact (sq_eq_one_iff.mp hs).resolve_right hu

end Langlands.Endoscopy.Generic
