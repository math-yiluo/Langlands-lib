import Langlands.Endoscopy.CoTempered.StarPrincipalRow

/-! # Extending finite descent to the spans of Jacquet iterates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank ECR.Spectrum Packet
open Packet.BlockProjection StarTableTests StarPrincipalTests
open StarDistributionTable (Tests evaluation)
open scoped Classical
universe t v k i g r o a w z b
set_option maxHeartbeats 6000000

namespace StarPrincipalRow
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]

private theorem extend {T : Tests B → Expansion B} {J F G : Jac B} {X Y : Set (Formal B)}
    {U P : Submodule ℂ (Formal B)}
    {hU : ∀ x ∈ U, complexEnd F x ∈ U} {hP : ∀ x ∈ P, complexEnd G x ∈ P}
    (u : U = Submodule.span ℂ X) (p : P = Submodule.span ℂ Y) (h : FiniteDescent T J F G X Y) :
    StarDistributionDescent.Descent (X := ↥U) (Y := ↥P)
      ((complexEnd F).restrict hU) ((complexEnd G).restrict hP) (complexEnd J)
      evaluation (pairing T U P) := by
  intro j s t
  let l := t.image (fun z => z.1.val)
  let r := t.image (fun z => z.2.val)
  have hl : (l : Set (Formal B)) ⊆ Submodule.span ℂ X := by
    rw [← u]
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact z.1.property
  have hr : (r : Set (Formal B)) ⊆ Submodule.span ℂ Y := by
    rw [← p]
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact z.2.property
  obtain ⟨l',xl,sl⟩ := Submodule.subset_span_finite_of_subset_span hl
  obtain ⟨r',yr,sr⟩ := Submodule.subset_span_finite_of_subset_span hr
  -- Fix the same tests and coefficients for the irreducibles and every pair in the rectangle.
  obtain ⟨n,q,c,h₁,h₂⟩ := h j s l' r' xl yr
  refine ⟨n,q,c,h₁,?_⟩
  intro z hz
  have hleft : z.1.val ∈ Submodule.span ℂ (l' : Set (Formal B)) :=
    sl (Finset.mem_image_of_mem _ hz)
  have hright : z.2.val ∈ Submodule.span ℂ (r' : Set (Formal B)) :=
    sr (Finset.mem_image_of_mem _ hz)
  change (T j).product (complexEnd F z.1.val) z.2.val + (T j).product z.1.val (complexEnd G z.2.val) =
    ∑ i, c i * (T (q i)).product z.1.val z.2.val
  refine Submodule.span_induction₂ (p := fun x y _ _ =>
    (T j).product (complexEnd F x) y + (T j).product x (complexEnd G y) =
      ∑ i, c i * (T (q i)).product x y) (fun x y hx hy => h₂ x hx y hy) ?_ ?_ ?_ ?_ ?_ ?_ hleft hright
  · intros; simp
  · intros; simp
  · intro x y z _ _ _ hx hy
    simp only [map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib]
    rw [add_add_add_comm,hx,hy]
  · intro x y z _ _ _ hy hz
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    rw [add_add_add_comm,hy,hz]
  · intro a x y _ _ hxy
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_add, hxy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · intro a x y _ _ hxy
    simp only [map_smul, smul_eq_mul, ← mul_add, hxy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {M : TableLabels B W} {N : ℕ} {jac : W → ℕ → Jac B}
    {Z : Set (Case.{t,v,k,i,g,r,o,a,w,z,b} D M N jac)}

private structure Realization (C : Case.{t,v,k,i,g,r,o,a,w,z,b} D M N jac) where
  A : StableSubspace.{z,max (r+1) g v} (jac C.ρ C.d)
  start : vec B C.x ∈ A.stable
  finish : vec B C.y ∈ A.stable
  ε : ℂ
  sign : C.copies.card ≤ 1 → ε = 1 ∨ ε = -1
  top : divided A.K C.copies.card (A.T ⟨vec B C.x,start⟩) = ε • A.T ⟨vec B C.y,finish⟩
  above : divided A.K (C.copies.card+1) (A.T ⟨vec B C.x,start⟩) = 0
  span : A.stable = orbit B (jac C.ρ C.d) C.x C.y

private def factor (f : ∀ C : Case.{t,v,k,i,g,r,o,a,w,z,b} D M N jac, Realization C)
    (C : Case.{t,v,k,i,g,r,o,a,w,z,b} D M N jac) :
    StarTableDiagrams.Factor.{t,v,k,i,g,r,o,w,z} M N jac :=
  ⟨C.x,C.y,C.tx,C.ty,C.hx,C.hy,C.same,C.ρ,C.d,C.copies,rfl,(f C).A,(f C).start,(f C).finish,
    (f C).ε,(f C).sign,(f C).top,(f C).above⟩

private theorem split (f : ∀ C : Case.{t,v,k,i,g,r,o,a,w,z,b} D M N jac, Realization C)
    {x y : Key K} {J : Jac B} {copies : Finset (B.P x).I} {s : A (B.P x).I} {s' : A (B.P y).I}
    (h : Split D Z x y J copies s s') :
    StarDistributionTable.Split D (factor f '' Z) x y J copies s s' := by
  obtain ⟨n,hn,m,hm,nx,mx,ny,my,kn,km,T,hd,hc,hs,ht⟩ := h
  refine ⟨_, Set.mem_image_of_mem _ hn, _, Set.mem_image_of_mem _ hm,
    nx,mx,ny,my,kn,km,pairing T (f n).A.stable (f m).A.stable,?_,hc,hs,ht⟩
  exact extend (hU := (f n).A.invariant) (hP := (f m).A.invariant) (f n).span (f m).span hd

end StarPrincipalRow
open StarPrincipalRow

theorem starPrincipalRow : StarPrincipalRowStatement.{t,v,k,i,g,r,o,a,w,z,b} := by
  intro principal mixed V _ _ L G K ht B act W _ M jac σ ρ d C h
  have realize (c : Case.{t,v,k,i,g,r,o,a,w,z,b} (L.transfer K) M G.degree jac) :
      Nonempty (Realization c) := by
    obtain ⟨cal⟩ := c.principal
    obtain ⟨⟨x,y,tx,ty,hx,hy,same,τ,e,copies,sel,A,i₁,i₂,ε,sign,top,above⟩,
        ex,ey,eτ,ee,_,_,span⟩ := principal mixed L G K ht act M jac c.x c.y c.ρ c.d
          c.hx c.hy c.tx c.ty c.same cal
    dsimp only at ex ey eτ ee span
    -- The factor's selection equation identifies the whole set of copies.
    subst x y τ e copies
    exact ⟨⟨A,i₁,i₂,ε,sign,top,above,span⟩⟩
  let f := fun c => Classical.choice (realize c)
  obtain ⟨Z,closed,outer⟩ := h
  refine ⟨factor f '' Z,?_,fun s => StarPrincipalRow.split f (outer s)⟩
  rintro _ ⟨c,hc,rfl⟩ big
  obtain ⟨ind,recursion⟩ := closed c hc big
  refine ⟨ind,?_⟩
  intro s one
  obtain ⟨s',det,h⟩ := recursion s one
  exact ⟨s',det,StarPrincipalRow.split f h⟩

end Langlands.Endoscopy.CoTempered
