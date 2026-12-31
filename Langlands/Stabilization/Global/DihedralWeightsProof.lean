import Langlands.Stabilization.Global.DihedralWeights

/-! # Recovering the weights on opposite real signs -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj Classical MatrixGroups
open Langlands.Global Langlands.Endoscopy.EllipticSL2 MeasureTheory
open Langlands.Endoscopy.EllipticSL2.RealSheets

namespace Langlands.Stabilization.Global
open HeckeSpectrum Dihedral
universe w u k z
attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

namespace Dihedral.Recovery

private theorem project {L : Type*} [Fintype L] {r : L → L} (hr : Function.Involutive r)
    (m : L → ℕ) (p : L → ℂ) (x x' y s : ℂ)
    (hx : x = ∑ b, (m b : ℂ) * p b) (hx' : x' = ∑ b, (m b : ℂ) * p (r b))
    (hy : y = (x + x') / 2) (hs : s = 2 * (x - x')) :
    y = ∑ b, ((m b : ℂ) + m (r b)) / 2 * p b ∧
    s = ∑ b, 2 * ((m b : ℂ) - m (r b)) * p b := by
  let e : Equiv.Perm L := ⟨r, r, hr, hr⟩
  have he : x' = ∑ b, (m (r b) : ℂ) * p b := by
    rw [hx', ← Equiv.sum_comp e (fun b => (m b : ℂ) * p (r b))]
    exact Finset.sum_congr rfl fun b _ => by change (m (r b) : ℂ) * p (r (r b)) = _; rw [hr]
  constructor
  · rw [hy, hx, he, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [hs, hx, he, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {D : Type}
  {B : HeckeSystem X D} {e : D} {c : Class X}
  {S : Finset (FinitePlace F)} {f : X.Level S}
  {I W : X.U.ClassParts X.D} {T : B.Classes}
  {P : Pair B e c} {R : PacketTest.{k,z} X S f}

private theorem stableUnique (hall : ∀ b, P.Check I W T R b)
    {y : R.Labels → ℂ} (hy : R.StableWeights W c y) (z : R.Labels → ℂ) :
    R.StableWeights W c z ↔ ∀ b, z b = y b := by
  constructor
  · intro hz b
    obtain ⟨h,u,_,hu,hh,_⟩ := hall b
    simpa [hh] using (hz h u hu).symm.trans (hy h u hu)
  · intro h
    rwa [funext h]

private theorem torusUnique (hall : ∀ b, P.Check I W T R b)
    {s : R.Labels → ℂ} (hs : P.TorusWeights T R s) (z : R.Labels → ℂ) :
    P.TorusWeights T R z ↔ ∀ b, z b = s b := by
  constructor
  · intro hz b
    obtain ⟨h,u,g,hu,hh,hg,_⟩ := hall b
    simpa [hh] using (hz h u hu (g e) (hg e)).symm.trans (hs h u hu (g e) (hg e))
  · intro h
    rwa [funext h]

private theorem comparison (m : R.Labels → ℕ) (r : R.Labels → R.Labels)
    (hr : ∀ b, R.globalSign (r b) = -R.globalSign b) :
    m = R.multiplicity ↔ (∀ b, (1 : ℂ) / 2 = ((m b : ℂ) + m (r b)) / 2) ∧
      ∀ b, 2 * R.globalSign b = 2 * ((m b : ℂ) - m (r b)) := by
  have hm (b : R.Labels) : (R.multiplicity b : ℂ) = (1 + R.globalSign b) / 2 := by
    have h : R.globalSign b ^ 2 = 1 := by
      unfold PacketTest.globalSign
      rw [← Finset.prod_pow]
      simp [R.square]
    change ((if R.globalSign b = 1 then 1 else 0 : ℕ) : ℂ) = _
    rcases sq_eq_one_iff.mp h with h | h <;> rw [h] <;> norm_num
  constructor
  · rintro rfl
    constructor <;> intro b <;> rw [hm, hm, hr] <;> ring
  · rintro ⟨hy,hs⟩
    funext b
    apply Nat.cast_injective (R := ℂ)
    rw [hm]
    linear_combination -(hy b) - (hs b) / 4

set_option maxHeartbeats 1600000 in
private theorem weights (href : DihedralReflectionStatement.{k,z})
    (htwist : DihedralSelfTwistStatement.{k,z}) (hadm : B.Admissible)
    (hc : B.ClassIdentity id (I - W) T) (hw : X.Stable W) (ht : (B.Y e).Stable (T e))
    (hS : X.V ⊆ S) (ho : P.SoleFibre T S) (v : R.places)
    (check : B.iota e = 1 / 4 ∧ ∀ b, P.Check I W T R b) (hp : R.RealProducts B e v)
    (m : R.Labels → ℕ) (hm : R.Presents I c m) : P.Weights W T R v m := by
  obtain ⟨α,J,ha,hJ,hclose,hreal⟩ := hp
  obtain ⟨τ,_,hs,hi,hflip,_⟩ := htwist R v α ha
  let r := R.relabel v τ
  have hr : ∀ b, R.globalSign (r b) = -R.globalSign b := fun b => (hflip b).1
  let y := fun b => ((m b : ℂ) + m (r b)) / 2
  let s := fun b => 2 * ((m b : ℂ) - m (r b))
  have hprod (h : R.Tests) (u : X.Level S) (hu : u.val = R.product.tensor h) :
      W (includeLevel u) c = ∑ b, y b * R.productTrace b h ∧
      ∀ g, (B.M e).Matches (includeLevel u) g →
        T e g P.first + T e g P.second = ∑ b, s b * R.productTrace b h := by
    let A := R.atProduct h u hu
    obtain ⟨_,_,dg,_,d,_,_,_,dt,_,a,t,hfac⟩ := hreal h u hu
    obtain ⟨q,hq⟩ := hclose (h v)
    have hq' : ∀ x, q.val x = (h v).val (α.symm (dilate (-1) (α x))) := by
      intro x
      rw [← hJ, hq, ← hJ, α.apply_symm_apply]
      rfl
    obtain ⟨σ,_,hσ,_,_,htr⟩ := htwist A v α ha
    have he : σ = τ := by
      ext b
      exact ha.1 ((hσ b).trans (hs b).symm)
    subst σ
    obtain ⟨u',hu',g,_,hg,_,_,_,_,hy,hs',_⟩ :=
      href P I W T hadm hc hw ht hS ho A v dg dt a t J hfac q hq
    have hx' : I (includeLevel u') c = ∑ b, (m b : ℂ) * R.productTrace (r b) h := by
      rw [hm (Function.update h v q) u' hu']
      exact Finset.sum_congr rfl fun b _ => congrArg ((m b : ℂ) * ·) ((htr q hq').2 b)
    obtain ⟨h₁,h₂⟩ := project hi m (fun b => R.productTrace b h) _ _ _ _ (hm h u hu) hx' hy hs'
    refine ⟨h₁, fun g' hg' => ?_⟩
    rw [ht g' (g e) (hg'.symm.trans (hg e))]
    exact h₂
  have hy : R.StableWeights W c y := fun h u hu => (hprod h u hu).1
  have hs' : P.TorusWeights T R s := fun h u hu => (hprod h u hu).2
  refine ⟨check.1,τ,hi,hr,stableUnique check.2 hy,torusUnique check.2 hs',?_⟩
  rw [stableUnique check.2 hy, torusUnique check.2 hs']
  exact comparison m r hr

end Dihedral.Recovery

theorem dihedralWeights : DihedralWeightsStatement.{w,u,k,z} := by
  intro hcomp href htwist F _ _ Idx A D H i hq t ht X B I
  obtain ⟨V,W,U,T,hI,hW,hT,hc,hchecks⟩ := hcomp D H i hq t ht
  refine ⟨V,W,U,T,hI,hW,hT,hc,?_⟩
  intro e c P S hS ho f R v hsep hp m hm
  exact Dihedral.Recovery.weights href htwist (H.admissible i) hc hW.stable (hT e).stable
    hS ho v (hchecks P hS ho R hsep) hp m hm

end Langlands.Stabilization.Global
