import Langlands.Endoscopy.Weighted.DiagramCenters

/-! # Removing Weyl corrections in the action on a centralizer diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection
open scoped TensorProduct

universe u v
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T}

/-- Restriction of the left action on cocharacters to the connected centre. -/
def diagramCenterAction (D : BasedDatum.{0,0,0}) (a : D.datum.Aut) :
    centralLattice D →ₗ[ℤ] centralLattice D :=
  a.coweightEquiv.symm.toLinearMap.restrict (p := centralLattice D) (q := centralLattice D) (by
    intro x hx
    rw [centralLattice, Submodule.mem_iInf] at hx ⊢
    intro i
    obtain ⟨j,rfl⟩ := a.indexEquiv.surjective i
    change D.datum.root' (a.indexEquiv j) (a.coweightEquiv.symm x) = 0
    rw [a.root'_coweightEquiv]
    exact LinearMap.mem_ker.mp (hx j))

/-- Action of one Galois element before passing to based pairs. The
ambient lift acts on the original torus, with different Weyl corrections
on the quotient torus, the fixed torus and the endoscopic torus. -/
structure DiagramTransport (C : DiagramAmbient P H G)
    (a : A.datum.Aut) (b : B.datum.Aut) (d : D'.datum.Aut) (h : H.datum.Aut)
    (g : G.datum.Aut) where
  lift : D.Y ≃ₗ[ℤ] D.Y
  w₁ : A.datum.weylGroup
  w₂ : B.datum.weylGroup
  w' : D'.datum.weylGroup
  wH : H.datum.weylGroup
  wG : G.datum.weylGroup
  quotient : ∀ y, T.π (lift y) = (w'.val * d).coweightEquiv.symm (T.π y)
  fixed : ∀ y, lift (C.g y) = C.g ((wG.val * g).coweightEquiv.symm y)
  endoscopic : ∀ y, lift (T.f (C.h y)) = T.f (C.h ((wH.val * h).coweightEquiv.symm y))
  first : ∀ y, (w'.val * d).coweightEquiv.symm (T.e₁ y) =
    T.e₁ ((w₁.val * a).coweightEquiv.symm y)
  second : ∀ y, (wH.val * h).coweightEquiv.symm (C.h.symm (T.e₂ y)) =
    C.h.symm (T.e₂ ((w₂.val * b).coweightEquiv.symm y))

/-- Equivariance on both blocks of the diagram, with the two barred
centres carrying their respective intrinsic actions. -/
def DiagramEquivariant (k : Type u) [Field k]
    (s : (k ⊗[ℤ] A.Y) ≃ₗ[k] k ⊗[ℤ] B.Y)
    (z : DiagramCenter k D' ≃ₗ[k] DiagramCenter k H × DiagramCenter k G)
    (a : A.datum.Aut) (b : B.datum.Aut) (d : D'.datum.Aut) (h : H.datum.Aut)
    (g : G.datum.Aut) : Prop :=
  (∀ x, s (a.coweightEquiv.symm.baseChange ℤ k _ _ x) =
    b.coweightEquiv.symm.baseChange ℤ k _ _ (s x)) ∧
  ∀ y, z ((diagramCenterAction D' d).baseChange k y) =
    ((diagramCenterAction H h).baseChange k (z y).1,
      (diagramCenterAction G g).baseChange k (z y).2)

/-- The diagram transport identifies the based actions on matched
roots, preserves their multipliers, and intertwines the two blocks. -/
def DiagramActionsStatement : Prop :=
  ∀ {D D' E A B H G : BasedDatum.{0,0,0}} (T : DiagramTorusMaps D D' E A B)
    (P : DiagramRootTable T) (C : DiagramAmbient P H G),
    DiagramSemisimple A → DiagramSemisimple B →
    ∀ (Γ : Type v) [Group Γ] (a : Γ →* A.datum.Aut) (b : Γ →* B.datum.Aut)
      (d : Γ →* D'.datum.Aut) (h : Γ →* H.datum.Aut) (g : Γ →* G.datum.Aut),
      (∀ σ, (a σ).indexEquiv '' A.simple = A.simple) →
      (∀ σ, (b σ).indexEquiv '' B.simple = B.simple) →
      (∀ σ, Nonempty (DiagramTransport C (a σ) (b σ) (d σ) (h σ) (g σ))) →
      DiagramBasedActions P a b ∧
      ∀ (k : Type u) [Field k] [CharZero k] s z, IsDiagramSplitting k C s z →
        ∀ σ, DiagramEquivariant k s z (a σ) (b σ) (d σ) (h σ) (g σ)


end Langlands.Endoscopy.Weighted
