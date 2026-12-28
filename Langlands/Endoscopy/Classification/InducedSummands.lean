import Langlands.Endoscopy.Classification.LocalIntertwining

/-! # Residual summands in a second parabolic induction -/

noncomputable section
namespace Langlands.Endoscopy.Classification.Summands
open Langlands.Induction.BinaryTensor
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
universe g r s t o

variable {G H L : Type g} [Group G] [Group H] [Group L]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {U : Type s} [AddCommGroup U] [Module ℂ U]
    {J : Type o} [Fintype J] {Y : J → Type t}
    [∀ j, AddCommGroup (Y j)] [∀ j, Module ℂ (Y j)]
    {ρ : Representation ℂ H V} {τ : ∀ j, Representation ℂ H (Y j)}

/-- Keep the GL factor fixed when changing the residual representation. -/
def tensorRight (σ : Representation ℂ L U)
    {Z : Type t} [AddCommGroup Z] [Module ℂ Z] {π : Representation ℂ H Z}
    (T : ρ.IntertwiningMap π) : (external σ ρ).IntertwiningMap (external σ π) :=
  let l := Representation.IntertwiningMap.id (σ.comp (MonoidHom.fst L H))
  let r : Representation.IntertwiningMap (ρ.comp (MonoidHom.snd L H)) (π.comp (MonoidHom.snd L H)) :=
    ⟨T.toLinearMap, fun m => T.isIntertwining' m.2⟩
  l.tensor r

theorem tensorRight_tmul (σ : Representation ℂ L U)
    {Z : Type t} [AddCommGroup Z] [Module ℂ Z] {π : Representation ℂ H Z}
    (T : ρ.IntertwiningMap π) (u : U) (v : V) :
    tensorRight σ T (u ⊗ₜ[ℂ] v) = u ⊗ₜ[ℂ] (T v) := rfl

def tensor (d : Summands ρ τ) (σ : Representation ℂ L U) :
    Summands (external σ ρ) (fun j => external σ (τ j)) where
  inc j := tensorRight σ (d.inc j)
  proj j := tensorRight σ (d.proj j)
  retract j y := by
    induction y using TensorProduct.inductionOn with
    | tmul u v => rw [tensorRight_tmul,tensorRight_tmul,d.retract]
    | add _ _ ha hb => rw [map_add,map_add,ha,hb]
  orthogonal j k h y := by
    induction y using TensorProduct.inductionOn with
    | tmul u v => rw [tensorRight_tmul,tensorRight_tmul,d.orthogonal j k h,TensorProduct.tmul_zero]
    | add _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]
  total y := by
    induction y using TensorProduct.inductionOn with
    | tmul u v =>
      simp only [tensorRight_tmul]
      rw [← TensorProduct.tmul_sum,d.total]
    | add _ _ ha hb => simp only [map_add,Finset.sum_add_distrib,ha,hb]

section Induction
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
    (P : ParabolicModel G H)

/-- Allow different universes for the two inducing spaces. -/
def onSections {Z : Type t} [AddCommGroup Z] [Module ℂ Z] {π : Representation ℂ H Z}
    (T : ρ.IntertwiningMap π) : (P.ind ρ).IntertwiningMap (P.ind π) :=
  let h : Representation.IntertwiningMap (ρ.comp P.project) (π.comp P.project) :=
    ⟨T.toLinearMap,fun p => T.isIntertwining' (P.project p)⟩
  Langlands.Induction.smoothInducedMap P.P (twistIntertwining P.half.toMonoidHom h)

private def atPoint (ρ : Representation ℂ H V) (x : G) :
    Langlands.Induction.SmoothFunctions P.P
      (Langlands.twist P.half.toMonoidHom (ρ.comp P.project)) →ₗ[ℂ] V where
  toFun f := f.1.1 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def parabolic (d : Summands ρ τ) : Summands (P.ind ρ) (fun j => P.ind (τ j)) where
  inc j := onSections P (d.inc j)
  proj j := onSections P (d.proj j)
  retract j f := Subtype.ext (Subtype.ext (funext fun x => d.retract j (f.1.1 x)))
  orthogonal j k h f := Subtype.ext (Subtype.ext (funext fun x => d.orthogonal j k h (f.1.1 x)))
  total f := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    exact (map_sum (atPoint P ρ x)
      (fun j => onSections P (d.inc j) (onSections P (d.proj j) f)) Finset.univ).trans
        (d.total (f.1.1 x))
end Induction

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [TopologicalSpace L]
    (d : Summands ρ τ) (P : ParabolicModel G (L × H)) (σ : Representation ℂ L U)

def induceResidual : Summands (P.ind (external σ ρ)) (fun j => P.ind (external σ (τ j))) :=
  (d.tensor σ).parabolic P

theorem induceResidual_scalar (T : ρ.IntertwiningMap ρ) (j : J) (z : ℂ)
    (h : ∀ v, T (d.inc j v) = z • d.inc j v) (f) :
    onSections P (tensorRight σ T) ((d.induceResidual P σ).inc j f) =
      z • (d.induceResidual P σ).inc j f := by
  have hs (v : U ⊗[ℂ] Y j) :
      tensorRight σ T (tensorRight σ (d.inc j) v) = z • tensorRight σ (d.inc j) v := by
    induction v using TensorProduct.inductionOn with
    | tmul u v => rw [tensorRight_tmul,tensorRight_tmul,h,TensorProduct.tmul_smul]
    | add _ _ ha hb => rw [map_add,map_add,ha,hb,smul_add]
  exact Subtype.ext (Subtype.ext (funext fun x => hs (f.1.1 x)))

end Langlands.Endoscopy.Classification.Summands
