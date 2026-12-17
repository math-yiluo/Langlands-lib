import Langlands.Endoscopy.SimultaneousTransfer.Filtration

/-! # The image of the transfer by descent along the Levi filtration (MW I.4.11(i)) -/

namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w

namespace Layers

variable {D : Diagram.{u,v,w}} {L : Layers D}

/-- The extended image of every source class is a simultaneous family. -/
theorem Comparison.mem_simultaneous {T : D.source.Q →ₗ[ℂ] D.Elliptic}
    {U : D.source.Q →ₗ[ℂ] D.Extended} (hc : L.Comparison T U) (x : D.source.Q) :
    U x ∈ D.simultaneous := by
  have htop (e : D.E) : U x (D.top e) = T x e := congrFun (hc.top x) e
  refine ⟨hc.invariant x, fun e r => ?_, fun e r => ?_⟩
  · rw [htop e]
    exact hc.relevant x e r
  · rw [htop e]
    exact hc.irrelevant x e r

/-- Forward inclusion: the range of the top map lies in the projected subspace. -/
theorem Comparison.range_le {T : D.source.Q →ₗ[ℂ] D.Elliptic}
    {U : D.source.Q →ₗ[ℂ] D.Extended} (hc : L.Comparison T U) :
    LinearMap.range T ≤ D.projected := by
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨U x, hc.mem_simultaneous x⟩, hc.top x⟩

/-- A simultaneous family with no proper coordinates projects to the stable cuspidal
target. -/
theorem forgetLevis_mem_cuspidalTarget {y : D.Extended} (hy : y ∈ D.simultaneous)
    (hb : L.targetBelow 0 y) : D.forgetLevis y ∈ D.cuspidalTarget := by
  intro e _
  refine ⟨⟨?_, ?_⟩, hy.1 (D.top e)⟩
  · refine Submodule.mem_iInf _ |>.mpr fun r => LinearMap.mem_ker.mpr ?_
    change D.restrict e r (y (D.top e)) = 0
    rw [hy.2.1 e r]
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp (L.proper e r)
    exact hb p _ hp (Nat.zero_le _)
  · exact Submodule.mem_iInf _ |>.mpr fun r => LinearMap.mem_ker.mpr (hy.2.2 e r)

/-- One step of the descent: a simultaneous family below degree `n + 1` differs from
the extended image of a source class below degree `n + 1` by a simultaneous family
below degree `n`. -/
theorem exists_sub_targetBelow (hs : L.SourceGrading) (ht : L.TargetLeading)
    (hl : L.ProperLifting) {T : D.source.Q →ₗ[ℂ] D.Elliptic}
    {U : D.source.Q →ₗ[ℂ] D.Extended} (hc : L.Comparison T U) (n : ℕ)
    {y : D.Extended} (hy : y ∈ D.simultaneous) (hb : L.targetBelow (n+1) y) :
    ∃ x, L.targetBelow n (y - U x) := by
  have hlead := ht n y hy hb
  have hlift (p : L.AtDegree n) : ∃ a : L.cusp p.val,
      ∀ i : L.Fiber p.val, L.transfer p.val i.val i.property a.val = y i.val :=
    hl p.val p.property.1 (fun i => y i.val) fun i => ⟨hlead p i, hy.1 i.val⟩
  choose a ha using hlift
  obtain ⟨x, hxb, hxa⟩ := hs.lift n a
  refine ⟨x, fun p i hi hn => ?_⟩
  rw [Pi.sub_apply, hc.levi x p i hi, sub_eq_zero]
  rcases Nat.lt_or_eq_of_le hn with hlt | heq
  · rw [hxb p hlt, map_zero]
    exact hb p i hi hlt
  · let q : L.AtDegree n := ⟨p, L.representative p i hi, heq.symm⟩
    have hq : D.constant p x = (a q).val := hxa q
    rw [hq]
    exact (ha q ⟨i, hi⟩).symm

/-- Every simultaneous family below degree `n` projects into the range of the top map. -/
theorem forgetLevis_mem_range (hs : L.SourceGrading) (ht : L.TargetLeading)
    (hl : L.ProperLifting) {T : D.source.Q →ₗ[ℂ] D.Elliptic}
    {U : D.source.Q →ₗ[ℂ] D.Extended} (hc : L.Comparison T U)
    (hcusp : D.cuspidalTarget ≤ D.cuspidal.map T) (n : ℕ) :
    ∀ y ∈ D.simultaneous, L.targetBelow n y → D.forgetLevis y ∈ LinearMap.range T := by
  induction n with
  | zero =>
    intro y hy hb
    exact LinearMap.map_le_range (hcusp (forgetLevis_mem_cuspidalTarget hy hb))
  | succ n ih =>
    intro y hy hb
    obtain ⟨x, hx⟩ := exists_sub_targetBelow hs ht hl hc n hy hb
    obtain ⟨x', hx'⟩ :=
      ih (y - U x) (D.simultaneous.sub_mem hy (hc.mem_simultaneous x)) hx
    refine ⟨x' + x, ?_⟩
    rw [map_add, hx', ← hc.top x, ← map_add, sub_add_cancel]

end Layers

/-- MW I.4.11(i), the image equality: under source grading, target leading terms,
proper cuspidal lifting and comparison, the inclusion of the stable cuspidal target in
the image of the cuspidal space gives that the range of the top map is the projected
simultaneous subspace. -/
theorem filteredImage : FilteredImageStatement.{u,v,w} := by
  intro D L hs ht hl T U hc hcusp
  refine le_antisymm hc.range_le ?_
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨N, hN⟩ := L.bounded
  exact Layers.forgetLevis_mem_range hs ht hl hc hcusp N y hy
    fun p _ _ hn => absurd (hN p) (Nat.not_lt.mpr hn)

end Langlands.Endoscopy.SimultaneousTransfer
