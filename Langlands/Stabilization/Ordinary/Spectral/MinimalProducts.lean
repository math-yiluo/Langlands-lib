import Langlands.Stabilization.Ordinary.Spectral.OrbitalFibres

/-! # Elimination for the minimal Levi on a span of products -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 130000

open scoped Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral

open TestRestrictions

variable {V : Type*} [DecidableEq V] {H : V → Type*} [∀ v, AddCommGroup (H v)]
  [∀ v, Module ℂ (H v)] {T : Type*} [AddCommGroup T] [Module ℂ T] {Δ : Type*}
  {p : MultilinearMap ℂ H T} {R : Δ → T →ₗ[ℂ] ℂ}

/-- Target local restrictions when the auxiliary place `a` is used to
supply the double zero and `S` is the set subject to the single zero. -/
def localTarget (a : V) (S : Set V) (K D : ∀ v, Submodule ℂ (H v)) (v : V) :
    Submodule ℂ (H v) := if v = a then D v else if v ∈ S then K v else ⊤

/-- Data for products with unrestricted cuspidality. The spaces `H v` can
incorporate support constraints such as a fixed auxiliary component. -/
structure MinimalProducts (H : V → Type*) [∀ v, AddCommGroup (H v)] [∀ v, Module ℂ (H v)] where
  b : V
  a : V
  ne : a ≠ b
  S : Set V
  F : Set V
  aux : a ∈ F
  away : b ∉ S
  K : ∀ v, Submodule ℂ (H v)
  D : ∀ v, Submodule ℂ (H v)
  sub : ∀ v ∈ S, D v ≤ K v
  par : ∀ v, Set (Submodule ℂ (H v))
  B : V → Type
  e : ∀ v, B v → H v →ₗ[ℂ] H v
  X : ∀ v, B v → Submodule ℂ (H v)
  image : ∀ v, v ≠ b → ∀ i x, e v i x ∈ X v i
  finite : ∀ v, v ≠ b → ∀ x, ∃ s : Finset (B v), ∀ t, s ⊆ t → ∑ i ∈ t, e v i x = x
  cover : ∀ v, v ≠ b → ∀ i, ComponentCover (localTarget a S K D v) (X v i) (par v)

namespace MinimalProducts

variable (A : MinimalProducts H)

def target (v : V) := localTarget A.a A.S A.K A.D v

/-- Joint kernel of the local rows within a piece. -/
def nullPiece {E : Type*} [AddCommGroup E] [Module ℂ E] (X : Submodule ℂ E)
    (σ : Set (E →ₗ[ℂ] ℂ)) : Submodule ℂ E := X ⊓ ⨅ φ ∈ σ, LinearMap.ker φ

/-- The additional local data needed if there are global rows. -/
def Supports (p : MultilinearMap ℂ H T) (R : Δ → T →ₗ[ℂ] ℂ) : Prop :=
  ∀ v, v ≠ A.b → ∀ i, ∃ σ, FactorsOn p R v (A.e v i) (A.X v i) σ ∧
    ComponentCover (A.target v) (nullPiece (A.X v i) σ) (A.par v)

theorem supports_empty (p : MultilinearMap ℂ H T) :
    A.Supports p (fun _ : Empty => 0) := by
  intro v hv i
  refine ⟨∅, fun δ => δ.elim, ?_⟩
  simpa [nullPiece, target] using A.cover v hv i

private theorem split (h : A.Supports p R) (v : V) (hv : v ≠ A.b) :
    LocalExpansion p (fun _ => True) R v (A.target v) (A.par v) := by
  choose σ hf hc using h v hv
  let N := fun i => nullPiece (A.X v i) (σ i)
  have hn (i) : N i ≤ A.X v i := inf_le_left
  have piece (i) : OrbitalPiece p (fun _ => True) R v (A.target v) (A.par v)
      (A.e v i) (A.X v i) (A.X v i) (N i) (σ i) := {
    image := A.image v hv i
    cusp := le_rfl
    null := hn i
    retain := fun _ _ _ _ _ => trivial
    factor := hf i
    kernel := by
      intro x hx
      simp only [N, nullPiece, Submodule.mem_inf, hx, true_and, Submodule.mem_iInf,
        LinearMap.mem_ker]
    detect := fun _ hx _ => Submodule.mem_sup_left hx
    cover := A.cover v hv i
    coverC := A.cover v hv i
    coverN := hc i
    coverCN := by rw [inf_eq_right.mpr (hn i)]; exact hc i
  }
  apply localExpansion_of_pieces (A.e v) piece
  intro s _
  choose t ht using A.finite v hv
  exact ⟨s.biUnion t, fun x hx => ht x _ (Finset.subset_biUnion_of_mem t hx)⟩

/-- Product conditions for either comparison. No local expansion is assumed. -/
def conditions (h : A.Supports p R) : ProductConditions p (fun _ => True) R where
  b := A.b
  a := A.a
  ne := A.ne
  S := A.S
  F := A.F
  aux := A.aux
  away := A.away
  C := fun _ => ⊤
  K := A.K
  D := A.D
  J := A.target
  par := A.par
  two := products_mono p fun _ _ => ⟨A.a, A.b, A.ne, Submodule.mem_top, Submodule.mem_top⟩
  strong := by
    intro v _
    unfold target localTarget
    split_ifs with _ hs
    · exact le_rfl
    · exact A.sub _ hs
    · exact le_top
  atAux := by simp [target, localTarget]
  weak := by
    intro v hv
    unfold target localTarget
    rw [ite_eq_left hv]
    split
    · exact A.sub v hv
    · exact le_rfl
  split := A.split h

/-- The restriction in the minimal case uses the single-zero global space
and the joint kernel. Its test products have a double zero somewhere in `F`. -/
def restricted (p : MultilinearMap ℂ H T) (U : Submodule ℂ T) : Submodule ℂ T :=
  globalDoubleZero p (globalZero p A.S A.K ⊓ U) A.F A.D

theorem restricted_eq (h : A.Supports p R) (U : Submodule ℂ T) :
    (A.conditions h).restricted U = A.restricted p U := by
  have htop : globalZero p A.S A.K ≤ twoPlace p (fun _ => ⊤) :=
    products_mono p fun _ _ => ⟨A.a, A.b, A.ne, Submodule.mem_top, Submodule.mem_top⟩
  change globalDoubleZero p ((twoPlace p (fun _ => ⊤) ⊓ globalZero p A.S A.K) ⊓ U) A.F A.D = _
  rw [inf_eq_right.mpr htop]
  rfl

theorem eliminate [Fintype V] (h : A.Supports p R) {U : Submodule ℂ T}
    (hU : U = ⨅ δ, LinearMap.ker (R δ)) {L : T →ₗ[ℂ] ℂ}
    (hspec : ∀ v, v ≠ A.b → ∀ u ∈ Submodule.span ℂ (Set.range fun f => p.toLinearMap f v),
      ∀ J ∈ A.par v, LocalSpectrum (A.D v) J (L.comp u))
    (h0 : ∀ x ∈ A.restricted p U, L x = 0) :
    Submodule.span ℂ (Set.range p) ⊓ U ≤ LinearMap.ker L := by
  have he : products p (fun _ => True) = Submodule.span ℂ (Set.range p) := by simp [products]
  rw [← he]
  apply (A.conditions h).eliminate hU hspec
  rw [A.restricted_eq h]
  exact h0

universe w
variable {F : Type} [Field F] [NumberField F]
  {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} {M : D.Level} {N : DiscreteDomain.Model M}

/-- In the stable case, the extra cover is for the kernel of the local sums
of ordinary orbital integrals. -/
def Lifted (Q : N.basis.RegularNormalization) (p : MultilinearMap ℂ H M.Tests) : Prop :=
  ∀ v, v ≠ A.b → ∀ i, ∃ (I : Type) (J : I → Type) (_ : ∀ j, Fintype (J j))
    (τ : ∀ j, J j → H v →ₗ[ℂ] ℂ),
    DiscreteDomain.Model.OrbitalFibres Q p v τ (A.X v i) ∧
    (∀ j k x, τ j k (A.e v i x) = τ j k x) ∧
    ComponentCover (A.target v) (nullPiece (A.X v i) (Set.range fun j => ∑ k, τ j k)) (A.par v)

theorem supports_stable {Q : N.basis.RegularNormalization} {p : MultilinearMap ℂ H M.Tests}
    (h : A.Lifted Q p) : A.Supports p N.stableRow := by
  intro v hv i
  obtain ⟨I, J, _, τ, hf, he, hc⟩ := h v hv i
  exact ⟨_, hf.factors he, hc⟩

end MinimalProducts

end Langlands.Stabilization.Ordinary.Spectral
