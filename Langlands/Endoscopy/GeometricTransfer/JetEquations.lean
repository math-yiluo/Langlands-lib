import Langlands.Endoscopy.GeometricTransfer.JetDual
import Langlands.Endoscopy.GeometricTransfer.Equations
import Langlands.Endoscopy.GeometricTransfer.ArchLocalization

/-! # Continuous duals of the local elliptic equations -/

noncomputable section
open Module Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer

universe u v w

/-- A local orbital quotient presented by a closed system of formal coefficients. -/
structure JetModel (X : Type u) [AddCommGroup X] [Module ℂ X] where
  Space : Type v
  [add : AddCommGroup Space]
  [mod : Module ℂ Space]
  [topology : TopologicalSpace Space]
  loc : X →ₗ[ℂ] Space
  onto : Function.Surjective loc
  Index : Type w
  coeff : Space →L[ℂ] Index → ℂ
  closed : IsClosedEmbedding coeff

attribute [instance] JetModel.add JetModel.mod JetModel.topology

namespace JetModel
open JetDual
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (P : JetModel X) (Q : JetModel Y)

theorem realized : Realized P.Space := realized_of_closedEmbedding P.coeff P.closed

instance separating : SeparatingDual ℂ P.Space :=
  separating_of_injective P.coeff P.closed.injective

/-- Pull a continuous functional on local tests back to the global test space. -/
def lift : (P.Space →L[ℂ] ℂ) →ₗ[ℂ] Dual ℂ X where
  toFun f := f.toLinearMap.comp P.loc
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def forms : Submodule ℂ (Dual ℂ X) := LinearMap.range P.lift

theorem lift_injective : Function.Injective P.lift := by
  intro f g h
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := P.onto y
  exact DFunLike.congr_fun h x

variable (T : X →ₗ[ℂ] Y) (L : P.Space →L[ℂ] Q.Space)
  (comm : ∀ x, Q.loc (T x) = L (P.loc x))

include comm in
theorem pull_map :
    (LinearMap.range (pull L)).map P.lift = Q.forms.map T.dualMap := by
  rw [forms, ← LinearMap.range_comp, ← LinearMap.range_comp]
  congr 1
  ext f x
  change f (L (P.loc x)) = f (Q.loc (T x))
  rw [comm]

include comm in
theorem map_forms (hinj : Function.Injective L) : Q.forms.map T.dualMap = P.forms := by
  rw [← P.pull_map Q T L comm, LinearMap.range_eq_top.mpr (pull_surjective P.realized L hinj),
    Submodule.map_top, forms]

include comm in
theorem supported_kernel :
    LinearMap.ker T.dualMap ⊓ Q.forms = (ann (LinearMap.range L.toLinearMap)).map Q.lift := by
  ext f
  constructor
  · rintro ⟨hf, g, rfl⟩
    refine ⟨g, ?_, rfl⟩
    rintro y ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := P.onto z
    change g (L (P.loc x)) = 0
    rw [← comm]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hf) x
  · rintro ⟨g, hg, rfl⟩
    refine ⟨LinearMap.mem_ker.mpr ?_, ⟨g, rfl⟩⟩
    ext x
    change g (Q.loc (T x)) = 0
    rw [comm]
    exact hg _ ⟨_, rfl⟩

include comm in
theorem kernel_equations {ι : Type*} {B : ι → Type*} [∀ i, AddCommGroup (B i)]
    [∀ i, Module ℂ (B i)] (A : ∀ i, JetModel (B i))
    (R : ∀ i, Y →ₗ[ℂ] B i) (M : ∀ i, Q.Space →L[ℂ] (A i).Space)
    (hR : ∀ i y, (A i).loc (R i y) = M i (Q.loc y))
    (image : LinearMap.range L.toLinearMap = ⨅ i, LinearMap.ker (M i).toLinearMap) :
    LinearMap.ker T.dualMap ⊓ Q.forms = ⨆ i, (A i).forms.map (R i).dualMap := by
  rw [P.supported_kernel Q T L comm, image, ann_equations Q.realized, Submodule.map_iSup]
  exact iSup_congr fun i => Q.pull_map (A i) (R i) (M i) (hR i)

end JetModel

namespace ArchOrbital
variable (A : ArchOrbital.{u,v,w}) (S : Set A.X) {ι : Type*}
  (J : A.Local S →L[ℂ] (ι → ℂ)) (hJ : IsClosedEmbedding J)

/-- A closed coefficient chart on the quotient by the closed germ kernel. -/
def jetModel : JetModel A.Q where
  Space := A.Local S
  loc := (A.localize S).toLinearMap
  onto := (A.germKernel S).mkQ_surjective
  Index := ι
  coeff := J
  closed := hJ

theorem mem_jetForms (f : Dual ℂ A.Q) :
    f ∈ (A.jetModel S J hJ).forms ↔
      ∃ d : A.supported S, d.val.toLinearMap = f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨A.supportedEquiv S g, rfl⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨g, rfl⟩ := (A.supportedEquiv S).surjective d
    exact ⟨g, rfl⟩

end ArchOrbital
end Langlands.Endoscopy.GeometricTransfer

namespace Langlands.Endoscopy.SimultaneousTransfer.Diagram
open GeometricTransfer
universe u v w a b
variable (D : Diagram.{u,v,w}) (W : ∀ i, JetModel.{_,a,b} (D.stable i).Q)
  (U : ∀ e r, JetModel.{_,a,b} (D.auxiliary e r).Q)

/-- Use the same local target for all occurrences of a given pair. -/
def equationModel : ∀ k : D.Equation, JetModel.{_,a,b} (D.equationTests k).Q
  | .irrelevant e r => U e r
  | .fixedPart i _ => W i
  | .common i _ _ => W i

variable [∀ i, Finite (D.aut i)]

/-- Given the global image, local image equality reduces to lifting tuples satisfying
the local equations to the projected simultaneous space. -/
theorem jet_local_image (P : JetModel D.source.Q) (Q : JetModel D.Elliptic)
    (T : D.source.Q →ₗ[ℂ] D.Elliptic) (L : P.Space →L[ℂ] Q.Space)
    (comm : ∀ x, Q.loc (T x) = L (P.loc x))
    (M : ∀ k, Q.Space →L[ℂ] (D.equationModel W U k).Space)
    (hM : ∀ k y, (D.equationModel W U k).loc (D.equationMap k y) = M k (Q.loc y))
    (cov : D.Covered) (hT : LinearMap.range T = D.projected)
    (hlift : ∀ y, (∀ k, M k y = 0) → ∃ z ∈ D.projected, Q.loc z = y) :
    LinearMap.range L.toLinearMap = ⨅ k, LinearMap.ker (M k).toLinearMap := by
  ext y
  rw [Submodule.mem_iInf]
  constructor
  · rintro ⟨x, rfl⟩ k
    obtain ⟨x, rfl⟩ := P.onto x
    have hx : T x ∈ D.projected := hT ▸ LinearMap.mem_range_self T x
    change M k (L (P.loc x)) = 0
    rw [← comm, ← hM, (D.projected_iff_equations cov _).mp hx k, map_zero]
  · intro hy
    obtain ⟨z, hz, rfl⟩ := hlift y hy
    rw [← hT] at hz
    obtain ⟨x, rfl⟩ := hz
    exact ⟨P.loc x, (comm x).symm⟩

/-- Local elliptic image and continuous descent give the three families of relations
in the continuous local dual, pulled back to global coordinates. -/
theorem jet_kernel (P : JetModel D.source.Q) (Q : JetModel D.Elliptic)
    (T : D.source.Q →ₗ[ℂ] D.Elliptic) (L : P.Space →L[ℂ] Q.Space)
    (comm : ∀ x, Q.loc (T x) = L (P.loc x))
    (M : ∀ k, Q.Space →L[ℂ] (D.equationModel W U k).Space)
    (hM : ∀ k y, (D.equationModel W U k).loc (D.equationMap k y) = M k (Q.loc y))
    (image : LinearMap.range L.toLinearMap = ⨅ k, LinearMap.ker (M k).toLinearMap) :
    LinearMap.ker T.dualMap ⊓ Q.forms =
      D.relations (fun i => (W i).forms) (fun e r => (U e r).forms) := by
  rw [P.kernel_equations Q T L comm (D.equationModel W U) D.equationMap M hM image,
    D.relations_eq_iSup]
  apply iSup_congr
  intro k
  cases k <;> rfl

end Langlands.Endoscopy.SimultaneousTransfer.Diagram
