import Langlands.Endoscopy.Parameter.LocalWDInjection
import Langlands.Endoscopy.Parameter.LocalWDSurjection

/-! # Equivalence of local L-classes and Frobenius-semisimple Weil–Deligne classes -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Weil.Local LocalKind Correspondence
universe u v

theorem localWDClassStatement : LocalWDClassStatement.{u,v} :=
  fun _ _ F n => ⟨localWDClass_injective F n, localWDClass_surjective F n⟩

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (n : ℕ+)

/-- At each positive rank, the geometric graph and upper-root derivative give
coordinates on the native Frobenius-semisimple parameter classes. -/
def localWDEquiv : LClass nonarchimedean (localWeilGroup F) n ≃ WeilDeligneClass.{u,v} F n :=
  Equiv.ofBijective (localWDClass F n) (localWDClassStatement p F n)

@[simp] theorem localWDEquiv_apply (c : LClass nonarchimedean (localWeilGroup F) n) :
    localWDEquiv.{u,v} F n c = localWDClass.{u,v} F n c := rfl

end Langlands.Endoscopy.Parameter
