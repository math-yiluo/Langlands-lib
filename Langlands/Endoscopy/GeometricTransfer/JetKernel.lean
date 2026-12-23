import Langlands.Endoscopy.GeometricTransfer.JetFamily

/-! # The three families of relations on local continuous duals -/

noncomputable section
open Module
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.JetModel

universe u v w t
variable {X : Type u} [AddCommGroup X] [Module ℂ X]

/-- A distribution space in coordinates on the continuous local dual.
The coordinates may incorporate a choice of Haar measure. -/
structure Distributions (P : JetModel.{u,v,w} X) where
  Space : Type t
  [add : AddCommGroup Space]
  [mod : Module ℂ Space]
  coord : Space ≃ₗ[ℂ] (P.Space →L[ℂ] ℂ)

attribute [instance] Distributions.add Distributions.mod

namespace Distributions
variable {P : JetModel X} (A : P.Distributions)

def eval : A.Space →ₗ[ℂ] Dual ℂ X := P.lift.comp A.coord.toLinearMap

theorem eval_injective : Function.Injective A.eval := P.lift_injective.comp A.coord.injective

theorem range_eval : LinearMap.range A.eval = P.forms := by
  rw [eval, LinearMap.range_comp, A.coord.range, Submodule.map_top, forms]

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {Q : JetModel Y} (B : Q.Distributions)

/-- Transpose a local map in distribution coordinates. -/
def transpose (L : P.Space →L[ℂ] Q.Space) : B.Space →ₗ[ℂ] A.Space :=
  A.coord.symm.toLinearMap.comp ((JetDual.pull L).comp B.coord.toLinearMap)

theorem eval_transpose (T : X →ₗ[ℂ] Y) (L : P.Space →L[ℂ] Q.Space)
    (comm : ∀ x, Q.loc (T x) = L (P.loc x)) (d : B.Space) :
    A.eval (A.transpose B L d) = T.dualMap (B.eval d) := by
  have h : A.coord (A.transpose B L d) = JetDual.pull L (B.coord d) :=
    A.coord.apply_symm_apply _
  ext x
  change A.coord (A.transpose B L d) (P.loc x) = B.coord d (Q.loc (T x))
  rw [h, comm]
  rfl

theorem transpose_surjective (L : P.Space →L[ℂ] Q.Space) (hinj : Function.Injective L) :
    Function.Surjective (A.transpose B L) :=
  A.coord.symm.surjective.comp ((JetDual.pull_surjective P.realized L hinj).comp B.coord.surjective)

theorem map_range_transpose (T : X →ₗ[ℂ] Y) (L : P.Space →L[ℂ] Q.Space)
    (comm : ∀ x, Q.loc (T x) = L (P.loc x)) :
    (LinearMap.range (A.transpose B L)).map A.eval = Q.forms.map T.dualMap := by
  rw [← B.range_eval, ← LinearMap.range_comp, ← LinearMap.range_comp]
  exact congrArg LinearMap.range (LinearMap.ext (A.eval_transpose B T L comm))

theorem map_ker_transpose (T : X →ₗ[ℂ] Y) (L : P.Space →L[ℂ] Q.Space)
    (comm : ∀ x, Q.loc (T x) = L (P.loc x)) :
    (LinearMap.ker (A.transpose B L)).map B.eval = LinearMap.ker T.dualMap ⊓ Q.forms := by
  rw [← B.range_eval]
  ext f
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨LinearMap.mem_ker.mpr ?_, d, rfl⟩
    rw [← A.eval_transpose B T L comm, LinearMap.mem_ker.mp hd, map_zero]
  · rintro ⟨hf, d, rfl⟩
    refine ⟨d, LinearMap.mem_ker.mpr (A.eval_injective ?_), rfl⟩
    rw [A.eval_transpose B T L comm, LinearMap.mem_ker.mp hf, map_zero]

end Distributions

variable {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, AddCommGroup (Y i)]
  [∀ i, Module ℂ (Y i)] {W : ∀ i, JetModel (Y i)} (B : ∀ i, (W i).Distributions)

/-- Distribution coordinates for the whole finite family. -/
abbrev tuple : (product W).Distributions where
  Space := ∀ i, (B i).Space
  coord := (LinearEquiv.piCongrRight fun i => (B i).coord).trans
    (LinearEquiv.ofBijective (assemble W) (assemble_bijective W))

theorem eval_tuple (d : ∀ i, (B i).Space) (y : ∀ i, Y i) :
    (tuple B).eval d y = ∑ i, (B i).eval (d i) (y i) :=
  pack_apply W (fun i => (B i).coord (d i)) y

end Langlands.Endoscopy.GeometricTransfer.JetModel

namespace Langlands.Endoscopy.SimultaneousTransfer.Diagram
open GeometricTransfer
universe u v w a b c
variable (D : Diagram.{u,v,w}) {W : ∀ i, JetModel.{_,a,b} (D.stable i).Q}
  {U : ∀ e r, JetModel.{_,a,b} (D.auxiliary e r).Q}
  (B : ∀ i, JetModel.Distributions.{_,a,b,c} (W i))
  (C : ∀ e r, JetModel.Distributions.{_,a,b,c} (U e r))

def equationDistributions : ∀ k, (D.equationModel W U k).Distributions
  | .irrelevant e r => C e r
  | .fixedPart i _ => B i
  | .common i _ _ => B i

variable [Fintype D.E]

abbrev ellipticJets (W : ∀ i, JetModel.{_,a,b} (D.stable i).Q) :=
  JetModel.product fun e => W (D.top e)

abbrev ellipticDist := JetModel.tuple fun e => B (D.top e)

variable {P : JetModel D.source.Q} (A : P.Distributions)
  (T : D.source.Q →ₗ[ℂ] D.Elliptic) (L : P.Space →L[ℂ] (D.ellipticJets W).Space)
  (comm : ∀ x, (D.ellipticJets W).loc (T x) = L (P.loc x))

def jetSum : (∀ e, (B (D.top e)).Space) →ₗ[ℂ] A.Space :=
  A.transpose (D.ellipticDist B) L

include comm in
theorem jetSum_pairing (d : ∀ e, (B (D.top e)).Space) (x : D.source.Q) :
    A.eval (D.jetSum B A L d) x = ∑ e, (B (D.top e)).eval (d e) (T x e) := by
  rw [jetSum, A.eval_transpose _ T L comm]
  exact JetModel.eval_tuple _ d (T x)

theorem jetSum_surjective (hinj : Function.Injective L) :
    Function.Surjective (D.jetSum B A L) := A.transpose_surjective _ L hinj

variable (M : ∀ k, (D.ellipticJets W).Space →L[ℂ] (D.equationModel W U k).Space)

def jetRelation (k : D.Equation) :
    (D.equationDistributions B C k).Space →ₗ[ℂ] (∀ e, (B (D.top e)).Space) :=
  (D.ellipticDist B).transpose (D.equationDistributions B C k) (M k)

variable [∀ i, Finite (D.aut i)]
  (hM : ∀ k y, (D.equationModel W U k).loc (D.equationMap k y) = M k ((D.ellipticJets W).loc y))

include hM in
theorem jetRelation_pairing (k : D.Equation) (d : (D.equationDistributions B C k).Space)
    (y : D.Elliptic) :
    ∑ e, (B (D.top e)).eval (D.jetRelation B C M k d e) (y e) =
      (D.equationDistributions B C k).eval d (D.equationMap k y) := by
  exact (JetModel.eval_tuple (fun e => B (D.top e)) (D.jetRelation B C M k d) y).symm.trans
    (DFunLike.congr_fun ((D.ellipticDist B).eval_transpose _ _ _ (hM k) d) y)

include comm hM in
theorem jetSum_kernel
    (image : LinearMap.range L.toLinearMap = ⨅ k, LinearMap.ker (M k).toLinearMap) :
    LinearMap.ker (D.jetSum B A L) = ⨆ k, LinearMap.range (D.jetRelation B C M k) := by
  apply Submodule.map_injective_of_injective (D.ellipticDist B).eval_injective
  rw [jetSum, A.map_ker_transpose _ T L comm, D.jet_kernel W U P _ T L comm M hM image,
    D.relations_eq_iSup, Submodule.map_iSup]
  apply iSup_congr
  intro k
  rw [jetRelation, (D.ellipticDist B).map_range_transpose _ _ _ (hM k)]
  cases k <;> rfl

end Langlands.Endoscopy.SimultaneousTransfer.Diagram
