import Langlands.Endoscopy.Classification.OrderedGradedImage
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # From graded generators to the ordered matrix criterion -/

noncomputable section
namespace Langlands.Endoscopy
open SimultaneousTransfer
open scoped Classical
universe u v w i g r o a b c d

namespace SimultaneousTransfer.Layers
variable {F : Diagram.{b,c,d}} (L : Layers F) (e : F.E)

private abbrev projectedAt := F.projected.map (LinearMap.proj e)

private theorem coord_mem {y : F.Extended} (hy : y ∈ F.simultaneous) :
    y (F.top e) ∈ projectedAt (F := F) e :=
  ⟨F.forgetLevis y, ⟨⟨y, hy⟩, rfl⟩, rfl⟩

include L in
/-- Extending a fixed cuspidal class by zero gives a simultaneous family. -/
private theorem cusp_mem : F.stableCuspidal e ⊓ F.fixed (F.top e) ≤ projectedAt (F := F) e := by
  intro q hq
  let y : F.Extended := Pi.single (F.top e) q
  have hz (j) (hj : j ≠ F.top e) : y j = 0 := Pi.single_eq_of_ne hj _
  have htop (a : F.E) (ha : a ≠ e) : y (F.top a) = 0 :=
    hz _ (fun he => ha (F.top.injective he))
  have hpair (a : F.E) (r : F.Relevant a) : y (F.pair a r) = 0 := by
    apply hz
    intro h
    exact L.proper a r ((L.top_iff _).mpr ⟨e, h.symm⟩)
  have hy : y (F.top e) = q := Pi.single_eq_same _ _
  rw [← hy]
  apply coord_mem
  refine ⟨?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = F.top e
    · subst j
      rw [hy]
      exact hq.2
    rw [hz _ hj]
    exact Submodule.zero_mem _
  · intro a r
    rw [hpair]
    by_cases ha : a = e
    · subst a
      rw [hy]
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _ |>.mp hq.1.1) r)
    rw [htop _ ha, map_zero]
  · intro a r
    by_cases ha : a = e
    · subst a
      rw [hy]
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _ |>.mp hq.1.2) r)
    rw [htop _ ha, map_zero]

/-- Impose the desired span condition only on the chosen elliptic coordinate. -/
private def boundedLifts (n : ℕ) (U : Submodule ℂ (F.stable (F.top e)).Q) :
    Submodule ℂ F.Extended where
  carrier := {y | y ∈ F.simultaneous ∧ L.targetBelow n y ∧ y (F.top e) ∈ U}
  zero_mem' := ⟨F.simultaneous.zero_mem, fun _ _ _ _ => rfl, U.zero_mem⟩
  add_mem' := fun ha hb => ⟨F.simultaneous.add_mem ha.1 hb.1,
    fun p i hi hn => by rw [Pi.add_apply, ha.2.1 p i hi hn, hb.2.1 p i hi hn, add_zero],
    U.add_mem ha.2.2 hb.2.2⟩
  smul_mem' := fun c _ ha => ⟨F.simultaneous.smul_mem c ha.1,
    fun p i hi hn => by rw [Pi.smul_apply, ha.2.1 p i hi hn, smul_zero],
    U.smul_mem c ha.2.2⟩

private theorem generated (S : Set (F.stable (F.top e)).Q) (ht : L.TargetLeading)
    (hg : L.GradedGenerators e S) : GeneratedAt (F := F) e S := by
  let U := Submodule.span ℂ (S ∩ (projectedAt (F := F) e : Set _))
  have aux (n : ℕ) : ∀ y ∈ F.simultaneous, L.targetBelow n y → y (F.top e) ∈ U := by
    induction n with
    | zero =>
      intro y hy hb
      have h : y (F.top e) ∈ F.stableCuspidal e ⊓ F.fixed (F.top e) :=
        forgetLevis_mem_cuspidalTarget hy hb e (Set.mem_univ _)
      exact (Submodule.span_mono (Set.inter_subset_inter_right S (L.cusp_mem e))) (hg.1 h)
    | succ n ih =>
      intro y hy hb
      have hz := hg.2 n (L.coordinates n y) fun p j => ⟨ht n y hy hb p j, hy.1 j.val⟩
      -- Lift the whole leading tuple at once, retaining both the bound and membership in U.
      have hmem : L.coordinates n y ∈ (L.boundedLifts e (n+1) U).map (L.coordinates n) := by
        refine (Submodule.span_le.mpr ?_) hz
        rintro _ ⟨z, ⟨hs, hb', hS⟩, rfl⟩
        exact ⟨z, ⟨hs, hb', Submodule.subset_span ⟨hS, coord_mem e hs⟩⟩, rfl⟩
      obtain ⟨z, ⟨hs, hb', hU⟩, he⟩ := hmem
      have hsmall : L.targetBelow n (y - z) := by
        intro p i hi hn
        rw [Pi.sub_apply, sub_eq_zero]
        rcases Nat.lt_or_eq_of_le hn with hlt | hdeg
        · rw [hb p i hi hlt, hb' p i hi hlt]
        · let q : L.AtDegree n := ⟨p, L.representative p i hi, hdeg.symm⟩
          exact (congrFun (congrFun he q) ⟨i, hi⟩).symm
      have h := U.add_mem (ih _ (F.simultaneous.sub_mem hy hs) hsmall) hU
      rwa [Pi.sub_apply, sub_add_cancel] at h
  obtain ⟨n, hn⟩ := L.bounded
  rintro _ ⟨x, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  exact aux n y hy fun p _ _ hp => False.elim (Nat.not_le_of_lt (hn p) hp)

end SimultaneousTransfer.Layers

namespace Classification.PacketTable.Transfers
open Packet OrderedCuts

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s)
    {F : Diagram.{b,c,d}} (m : F.Rows) (e : F.E) (A : Y.GridChart m e)

private def gridEval (C : Y.GridChart m e) : (F.stable (F.top e)).Q →ₗ[ℂ] Y.Grid :=
  LinearMap.pi fun i => LinearMap.pi fun j => (F.stable (F.top e)).eval (C.point i j)

/-- The regular diagonal detects membership in the projected simultaneous image. -/
private theorem grid_transfer (T : F.source.Q →ₗ[ℂ] F.Elliptic) (ht : F.Transfers m T)
    (hi : F.Image T) (hd : (m e).Determines) (q : (F.stable (F.top e)).Q) :
    Y.Attained (fun i => gridEval Y m e A q i i) ↔ q ∈ F.projected.map (LinearMap.proj e) := by
  rw [A.source, ← hi.2.1]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨T (F.source.classOf f), ⟨_, rfl⟩, hd.eq_of_eval_eq ?_⟩
    intro j
    obtain ⟨i, hi⟩ := A.covers j
    have hj : j = ⟨A.point i i, A.regular i⟩ := Subtype.ext hi.symm
    rw [hj]
    exact (ht e f _).trans (hf i)
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨f, rfl⟩ := F.source.kernel.mkQ_surjective x
    exact ⟨f, fun i => (ht e f ⟨A.point i i, A.regular i⟩).symm⟩

private theorem grid_from_generated (ha : NonarchimedeanStatement F m) (hd : (m e).Determines)
    (hg : Layers.GeneratedAt (F := F) e A.pure) : Y.GridSpan := by
  obtain ⟨T, ht, _, hi⟩ := ha
  have he := grid_transfer Y m e A T ht hi hd
  intro k hk hmatch
  obtain ⟨q, hq⟩ := A.tests k hk
  have heq : gridEval Y m e A q = Y.grid k := funext fun i => funext (hq i)
  have hmem : q ∈ F.projected.map (LinearMap.proj e) := by
    apply (he q).mp
    rw [heq]
    exact hmatch
  rw [← heq, ← Submodule.mem_comap]
  refine (Submodule.span_le.mpr ?_) (hg hmem)
  rintro z ⟨⟨t, ht'⟩, hz⟩
  have hpure : gridEval Y m e A z = Y.grid (pair t) := funext fun i => funext (ht' i)
  refine Submodule.subset_span ⟨⟨pair t, Submodule.subset_span ⟨t, rfl⟩, hpure.symm⟩, Or.inl ?_⟩
  intro i j
  have hz' := (he z).mpr hz
  obtain ⟨f, hf⟩ := (A.source _).mp hz'
  apply (A.source _).mpr
  -- For a pure tensor the product of the column and row is a multiple of the diagonal.
  refine ⟨gridEval Y m e A z i j • f, ?_⟩
  intro δ
  rw [map_smul, smul_eq_mul, hf δ, hpure]
  simp only [grid, pair, HarmonicAnalysis.Distribution.tensor_apply_tensor]
  ring

/-- Graded generation at an elliptic datum and the grid criterion for pure generators. -/
theorem orderedGradedImage : OrderedGradedImageStatement.{u,v,w,i,g,r,o,a,b,c,d} :=
  ⟨fun L e S => Layers.generated L e S, @grid_from_generated⟩

end Classification.PacketTable.Transfers
end Langlands.Endoscopy
