import Langlands.Stabilization.Local.WeilAbelianization

/-! # Extending a local two-term Weil class by an idèle class character -/

noncomputable section

namespace Langlands.Stabilization.Local.WeilExtension

open Langlands.Global Global.AdelicFunctoriality Global.CompletionPadic
open ClassFieldTheory.Global WeilLocalization WeilAbelianization

universe u v w

/-- The map from the local splitting kernel into the global splitting kernel. -/
def onKernel {L W Γ : Type*} [Group L] [Group W] [Group Γ] [TopologicalSpace L]
    [TopologicalSpace W] (q : W →* Γ) (j : L →ₜ* W) :
    (q.comp j.toMonoidHom).ker →ₜ* q.ker where
  toFun l := ⟨j l.val, l.property⟩
  map_one' := Subtype.ext (map_one j)
  map_mul' x y := Subtype.ext (map_mul j x.val y.val)
  continuous_toFun := (j.continuous.comp continuous_subtype_val).subtype_mk _

/-- At a finite place of full degree, an idèle class character prescribes
a unique extension precisely under equivariance, differential and local
restriction conditions. -/
def Statement : Prop :=
  ∀ {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
    {Ω : Type u} [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)
    (p : FinitePlace F), Subsingleton (FinitePlacesAbove E p) →
    ∀ j : Weil.Local.localWeilGroup (padicField p) →ₜ* S.WeilGroup, S.IsLocalWeilMap p j →
    ∀ {A : Type v} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
      {B : Type w} [CommGroup B] (D : Terms (E ≃ₐ[F] E) A B)
      (x : H10 D ((projection S E).comp j.toMonoidHom)) (ψ : IdeleClasses E →ₜ* A),
      ((∀ (g : E ≃ₐ[F] E) a, ψ (ideleClassEquiv g.toRingEquiv a) = D.first g (ψ a)) ∧
        (∀ a, D.d (ψ a) = 1) ∧
        (ψ.comp (toClasses S E)).comp (onKernel (projection S E) j) = character x) ↔
      ∃! z : H10 D (projection S E),
        localize j z = x ∧ character z = ψ.comp (toClasses S E)

end Langlands.Stabilization.Local.WeilExtension
