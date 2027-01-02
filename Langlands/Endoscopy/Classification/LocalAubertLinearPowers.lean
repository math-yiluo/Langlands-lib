import Langlands.Endoscopy.Classification.LocalPrincipalLinearNorm
import Langlands.Endoscopy.Classification.LocalPrincipalCutWeights
import Langlands.Endoscopy.Classification.LocalPrincipalMatrixRays
import Langlands.Endoscopy.Classification.AubertLeviChambers
import Langlands.Endoscopy.SimultaneousTransfer.MatrixChamberProof
import Langlands.Endoscopy.SimultaneousTransfer.StableClassRestriction

/-! # Rational matrix powers in the two projections of the linear norm -/

set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts.LinearNorm
open Langlands.GroupScheme Langlands.GeneralLinear SimultaneousTransfer ClassicalTits
open TwistedAubert Aubert.ActualCutComplex
open scoped PointInstances
universe u v r g m a b

variable {F : Type u} [Field F] [TopologicalSpace F]
    {G H M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine M.X.left]
    {α : G ≅ G} {β : M ≅ M} {L : LeviCoordinates α β}
    {K : Type v} [NormedField K] {n : ℕ} {B : BlockShape n}
    {A : L.WeightMatrices B K (Fin 2)} {π : Kˣ}

section Rational
variable {U : LocalGroup.{g}} {I : LocalGroup.{m}} {θ : MulAut U.X} {τ : MulAut I.X}
    {e : OrbitModel U θ α} {i : OrbitModel I τ β}
    {E : Type v} [Field E] [TopologicalSpace E]
    {ρ : U.X →* GeneralLinear n E} {x : Eˣ} {tw : Bool}

/-- A common scale in both projections and the two ambient matrix values on
rational points. The left side uses the twisted product when `tw` is true. -/
structure RationalMatrices (A : L.WeightMatrices B K (Fin 2)) (e : OrbitModel U θ α)
    (tw : Bool) (ρ : U.X →* GeneralLinear n E) (π : Kˣ) (x : Eˣ) where
  emb : Fin 2 → E →+* K
  topology : ∀ j, IsEmbedding (emb j)
  scale : ∀ j, Units.map (emb j).toMonoidHom x = π
  matrix : ∀ j z, A.value j (e.extend z) =
    Matrix.GeneralLinearGroup.map (emb j) (ρ (matrixArgument tw θ z))
  galois : A.descends π

theorem geometric {b : ℤ} (W : PairedWeights (k := .linear) (n := n) B b)
    (hb : 0 ≤ b) (hπ : ‖(π : K)‖ < 1) (hA : A.descends π) (k : ℕ) (hk : 0 < k) :
    L.GeometricChamber (A.chamber (π ^ k) W.w) := by
  have hsmall : ‖((π ^ k : Kˣ) : K)‖ < 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hπ hk.ne'
  apply (LeviCoordinates.matrixChamber A _ W.w b hsmall hb W.anti W.bound W.later W.earlier).1
  intro σ j
  obtain ⟨j',f,h,hf,fix,hl,hv⟩ := hA σ j
  exact ⟨j',f,h,hf,by rw [map_pow,fix],hl,hv⟩

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType M.X.hom]
    {D : Descent U θ I τ}

set_option maxHeartbeats 800000 in
theorem RationalMatrices.powers (p : RationalMatrices A e tw ρ π x)
    (hm : LeviModel L D e i) {b : ℤ} (W : PairedWeights (k := .linear) (n := n) B b)
    (hb : 0 ≤ b) (hπ : ‖(π : K)‖ < 1) :
    MatrixPowers G D e tw B ρ (fun j => x ^ (if tw then W.w j else 2 * W.w j))
      (fun k => i.chamber (A.chamber (π ^ k) W.w)) := by
  refine .ofCoordinates hm A p.emb p.topology ?_ π W.w b hπ p.galois hb
    W.anti W.bound W.later W.earlier ?_ (fun _ => rfl)
  · intro j z
    have inc : L.geometricInclusion (i.extend z) = e.extend (D.chart.i z) := by
      rw [OrbitModel.extend, L.geometricInclusion_baseChangeBasePoint, ← hm.point, D.inclusion]
      rfl
    have ht : θ (D.chart.i z) = D.chart.i (τ z) := by
      have h := D.chart.right 1 z
      change D.chart.j (1 * τ z) = D.chart.j 1 * θ (D.chart.i z) at h
      rw [one_mul, D.inclusion, D.inclusion, map_one, one_mul] at h
      exact h.symm
    rw [inc, p.matrix]
    simp only [matrixArgument, apply_ite D.chart.i, map_mul, ht]
  · intro j q
    by_cases h : tw = true
    · simp only [ite_eq_left h, map_mul, map_zpow, p.scale, two_mul, zpow_add]
    · simp only [ite_eq_right h, map_zpow, p.scale]

end Rational

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {N : NormData α (Iso.refl H)} {J : Type r} [Nonempty J] [Subsingleton J]
    {O : J → GroupScheme (Spec (CommRingCat.of F))} [∀ j, IsAffine (O j).X.left]
    {Q : ∀ j, LeviCoordinates (Iso.refl H) (Iso.refl (O j))}
    {C : ∀ j, (Q j).WeightMatrices B K (Fin 2)}

/-- On the ambient norm torus, the unordered diagonals have the same norms.
Permutation representatives must be available in both projections. -/
def Ambient (N : NormData α (Iso.refl H)) (A : L.WeightMatrices B K (Fin 2))
    (C : ∀ j, (Q j).WeightMatrices B K (Fin 2)) : Prop :=
  ∀ t, let p := N.chart.sourceT t * N.chart.e
       let q := N.chart.targetT (N.chart.ξPoints t) * N.chart.e'
       ∃ d : Fin n → Kˣ, Displays A p d ∧ Permutations A p ∧
         ∀ j, ∃ (e : Fin n → Kˣ) (ρ : Equiv.Perm (Fin n)),
           Displays (C j) q e ∧ Permutations (C j) q ∧ ∀ a, ‖(d a : K)‖ = ‖(e (ρ a) : K)‖

variable [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [LocallyOfFiniteType M.X.hom] [∀ j, LocallyOfFiniteType (O j).X.hom]
    {U : LocalGroup.{g}} {I : LocalGroup.{m}} {θ : MulAut U.X} {τ : MulAut I.X}
    {V : LocalGroup.{a}} {I' : J → LocalGroup.{b}}
    {D : Descent U θ I τ} {D' : ∀ j, Descent V 1 (I' j) 1}
    {e : OrbitModel U θ α} {f : OrbitModel V 1 (Iso.refl H)}
    {i : OrbitModel I τ β} {i' : ∀ j, OrbitModel (I' j) 1 (Iso.refl (O j))}

set_option maxHeartbeats 900000 in
theorem Ambient.incidence (tor : Ambient N A C) (linear : LinearNormChambersStatement.{u,v,r})
    (hm : LeviModel L D e i) (hm' : ∀ j, LeviModel (Q j) (D' j) f (i' j))
    {l : ℤ} (W : PairedWeights (k := .linear) (n := n) B l)
    (hl : 0 ≤ l) (hπ : ‖(π : K)‖ < 1) (hA : A.descends π) (hC : ∀ j, (C j).descends π)
    (k : ℕ) (hk : 0 < k) :
    let X := A.chamber (π ^ k) W.w
    let Y := fun j => (C j).chamber (π ^ k) W.w
    L.GeometricChamber X ∧ (∀ j, (Q j).GeometricChamber (Y j)) ∧
      PinnedChambers N e f (D.chart.i '' i.chamber X)
        (fun j => (D' j).chart.i '' (i' j).chamber (Y j)) := by
  intro X Y
  have hsmall : ‖((π ^ k : Kˣ) : K)‖ < 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hπ hk.ne'
  have hx := geometric W hl hπ hA k hk
  have hy := fun j => geometric W hl hπ (hC j) k hk
  exact ⟨hx,hy,PinnedChambers.ofModels hm hm' hx hy (fun j j' _ _ _ => Subsingleton.elim j j')
    ((linear N A C _ l W W hsmall hl (fun _ => rfl)).2 tor)⟩

end Langlands.Endoscopy.Classification.PrincipalCuts.LinearNorm
