import Langlands.Stabilization.Geometric.LeviFactorSpan
import Langlands.Stabilization.Geometric.OrbitalRepresentatives

/-! # Linear almost compact realization of the global epsilon classes -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Ordinary.TestRestrictions
open Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj Pointwise

universe u v w t r k l d

namespace Langlands.Stabilization.Geometric
namespace LeviEpsilon

open GeometricTests
attribute [local instance] Component.pointTopology partTopology domainTopology

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {m : GlobalLeviEmbedding M G}
    (O : V → Tests.{v,w})
    (r : ∀ i : V, (O i).Test →ₗ[ℂ] ((M.localGroup i.val).toMultipleGroup.points → ℂ))
    (hr : ∀ i, Function.Injective (r i))
    (s : Finset V)
    (A : ∀ v : s, Submodule ℂ ((M.localGroup v.val.val).toMultipleGroup.points → ℂ))
    (B : ∀ w : V, Submodule ℂ ((M.localGroup w.val).toMultipleGroup.points → ℂ))

/-- Functions obtained from actual local representatives, before passing
to orbital classes. -/
def functions : Submodule ℂ (M.Points V → ℂ) :=
  (singlePlaceSpan s (fun v => A v ⊓ LinearMap.range (r v))
    (fun i => B i ⊓ LinearMap.range (r i))).map (onComponents M V)

/-- Evaluate on the independent tuples of regular local arguments. -/
def regular : functions O r s A B →ₗ[ℂ] ((∀ i, (O i).Index) → ℂ) :=
  (regularOrbitalProduct O r hr).comp
    ((LinearMap.pi fun x => LinearMap.proj ⟨fun w => (x w).1, fun w => (x w).2⟩).comp
      (functions O r s A B).subtype)

theorem regular_product (f : functions O r s A B) (g : ∀ i, (O i).Test)
    (hf : ∀ x : M.Points V, f.val x = ∏ i, r i (g i) ⟨x.1 i, x.2 i⟩) :
    regular O r hr s A B f = fun y => ∏ i, (O i).orbital (y i) (g i) := by
  change regularOrbitalProduct O r hr
    (fun x => f.val ⟨fun i => (x i).1, fun i => (x i).2⟩) = _
  simp only [hf]
  exact regularOrbitalProduct_apply O r hr g

variable (P : LeviFactors m ζ K s (fun v => A v ⊓ LinearMap.range (r v))
    (fun i => B i ⊓ LinearMap.range (r i)))
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (e : m.Center Z W)

include P hV e in
theorem bounds (f : functions O r s A B) :
    f.val ∈ almostCompact ζ K ∧
    f.val ∘ forgetHeight W V ∈ (hecke ζ V hV ((centralHeight W).2.2.2 V) K).space ∧
    ∀ (i : M.Index) (a : RealCharacterDual F (M.component i).G),
      ∃ C : Set (M.ComponentPoints V (M.indices V i)), IsCompact C ∧
        C ⊆ {x | (M.height V i x).toAdd = a} ∧
        tsupport (fun x => f.val ⟨M.indices V i, x⟩) ∩ {x | (M.height V i x).toAdd = a} ⊆
          (W.heightKernel i V : Set (M.ComponentPoints V (M.indices V i))) * C := by
  obtain ⟨_, g, hg, rfl⟩ := f
  have h := P.mem hV e ⟨g, hg⟩
  exact ⟨h, almostCompact_restrict hV _ e h (fun i => (P.component i hV e ⟨g, hg⟩).1),
    fun i => P.compact_fibre i hV e ⟨g, hg⟩⟩

private theorem lift {X : Type*} [AddCommGroup X] [Module ℂ X]
    (a : X →ₗ[ℂ] ((∀ i, (O i).Index) → ℂ))
    (h : ∀ x, ∃ g ∈ singlePlaceSpan s (fun v => A v ⊓ LinearMap.range (r v))
      (fun i => B i ⊓ LinearMap.range (r i)), regularOrbitalProduct O r hr g = a x) :
    ∃ R : X →ₗ[ℂ] functions O r s A B, ∀ x, regular O r hr s A B (R x) = a x := by
  let q := regular O r hr s A B
  have ha : ∀ x, a x ∈ LinearMap.range q := by
    intro x
    obtain ⟨g, hg, he⟩ := h x
    exact ⟨⟨onComponents M V g, g, hg, rfl⟩, he⟩
  obtain ⟨j, hj⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  exact ⟨j.comp (a.codRestrict _ ha), fun x =>
    congrArg Subtype.val (LinearMap.congr_fun hj ⟨a x, ha x⟩)⟩

variable {H : V → Type r} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
  {T : Type k} [AddCommGroup T] [Module ℂ T] {U : V → Type l} [∀ i, Nonempty (U i)]
  {p : MultilinearMap ℂ H T} (D : ProductEvaluation p U)
  (J : ∀ i, Submodule ℂ (H i))
  (a : ∀ v : s, J v →ₗ[ℂ] (O v).Q) (b : ∀ i, H i →ₗ[ℂ] (O i).Q)
  (hb : ∀ i x, ∃ f : (O i).Test, r i f ∈ B i ∧ (O i).classOf f = b i x)

include hb in
/-- One linear choice on the whole span works for every family of local
linear forms on the orbital quotients. -/
theorem epsilon (ha : ∀ (v : s) x, ∃ f : (O v).Test, r v f ∈ A v ∧ (O v).classOf f = a v x) :
    ∃ R : globalZero p Set.univ J →ₗ[ℂ] functions O r s A B,
      (∀ x, regular O r hr s A B (R x) =
        D.epsilon s J (fun v => (regularValues (O v)).comp (a v))
          (fun i => (regularValues (O i)).comp (b i)) x) ∧
      ∀ (Γ : V → Type t) (L : ∀ i, (O i).Q →ₗ[ℂ] (Γ i → ℂ)) x,
        distributionProduct O L (regular O r hr s A B (R x)) =
          D.epsilon s J (fun v => (L v).comp (a v)) (fun i => (L i).comp (b i)) x := by
  obtain ⟨R, hR⟩ := lift O r hr s A B _ (D.epsilon_representative O r hr s J a b A B hb ha)
  refine ⟨R, hR, fun Γ L x => ?_⟩
  rw [hR]
  exact D.epsilon_distributions O L s J a b x

variable {S : V → Type d} [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
  (σ : ∀ i, H i →ₗ[ℂ] S i) (q : T →ₗ[ℂ] PiTensorProduct ℂ S)
  (hq : ∀ f, q (p f) = PiTensorProduct.tprod ℂ (fun i => σ i (f i)))
  (c : ∀ v : s, (J v ⊓ LinearMap.ker (σ v) : Submodule ℂ (H v)) →ₗ[ℂ] (O v).Q)
  (hk : ∀ i, LinearMap.ker (σ i) ≤ LinearMap.ker (b i))

include hq hb hk in
/-- On the global unstable intersection, only the ordinary orbital
classes are required to annihilate the local transfer kernels. -/
theorem unstable (hc : ∀ (v : s) x, ∃ f : (O v).Test, r v f ∈ A v ∧ (O v).classOf f = c v x) :
    ∃ R : (globalZero p Set.univ J ⊓ LinearMap.ker q : Submodule ℂ T) →ₗ[ℂ]
        functions O r s A B,
      (∀ x, regular O r hr s A B (R x) =
        D.unstableEpsilon s J (fun i => (regularValues (O i)).comp (b i)) σ q
          (fun v => (regularValues (O v)).comp (c v)) x) ∧
      ∀ (Γ : V → Type t) (L : ∀ i, (O i).Q →ₗ[ℂ] (Γ i → ℂ)) x,
        distributionProduct O L (regular O r hr s A B (R x)) =
          D.unstableEpsilon s J (fun i => (L i).comp (b i)) σ q
            (fun v => (L v).comp (c v)) x := by
  obtain ⟨R, hR⟩ := lift O r hr s A B _
    (D.unstableEpsilon_representative O r hr s J b A B hb σ q hq c hk hc)
  refine ⟨R, hR, fun Γ L x => ?_⟩
  rw [hR]
  exact D.unstableEpsilon_distributions O L s J b σ q hq c hk x

end LeviEpsilon
end Langlands.Stabilization.Geometric
