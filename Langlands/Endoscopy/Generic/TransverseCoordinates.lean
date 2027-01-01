import Langlands.Endoscopy.Generic.TwistedCoordinatesProof
import Langlands.Endoscopy.Generic.TwistedMixedProof

/-! # Strict coordinates for transverse products -/

noncomputable section
namespace Langlands.Endoscopy.Generic.Transverse
open Filter
open scoped _root_.Topology
open private Langlands.Endoscopy.Generic.TwistedCoordinates.Tangent
  Langlands.Endoscopy.Generic.TwistedCoordinates.linear
  Langlands.Endoscopy.Generic.TwistedCoordinates.mul
  Langlands.Endoscopy.Generic.TwistedCoordinates.chart
  from Langlands.Endoscopy.Generic.TwistedCoordinatesProof

universe g
variable {F : Type} [NontriviallyNormedField F]
  {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [CompleteSpace E]

/-- The tangent identity also gives the group law in the new chart. -/
private theorem rechart {e : OpenPartialHomeomorph E G} (he : ChartAddition F e) {u : E → G}
    (hu : Langlands.Endoscopy.Generic.TwistedCoordinates.Tangent e u (ContinuousLinearMap.id F E)) :
    ∃ c : OpenPartialHomeomorph E G, ChartAddition F c ∧ MixedTranslation F c e ∧
      ∀ z ∈ c.source, c z = u z := by
  obtain ⟨c,hc0,hc1,hc,hd⟩ := Langlands.Endoscopy.Generic.TwistedCoordinates.chart he hu univ_mem
  refine ⟨c, ⟨hc0,hc1,?_⟩, twistedMixed c e hc0 hc1 he.1 he.2.1 hd, fun z hz => (hc z hz).2⟩
  have h : HasStrictFDerivAt (fun z => e.symm (c z))
      (ContinuousLinearEquiv.refl F E : E →L[F] E) 0 := by
    apply hu.2.2.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hc0] with x hx
    rw [(hc x hx).2]
  have hc' : ContinuousAt c 0 := c.continuousAt hc0
  have ht : c 0 ∈ e.target := by rw [hc1, ← he.2.1]; exact e.map_source he.1
  have hi : HasStrictFDerivAt (fun x => c.symm (e x)) (ContinuousLinearMap.id F E) 0 := by
    have hl : ∀ᶠ x in 𝓝 0, c.symm (e (e.symm (c x))) = x := by
      filter_upwards [c.open_source.mem_nhds hc0,hc' (e.open_target.mem_nhds ht)] with x hx hx'
      rw [e.right_inv hx',c.left_inv hx]
    have h' := h.to_local_left_inverse (g := fun x => c.symm (e x)) hl
    rw [hc1, ← he.2.1, e.left_inv he.1] at h'
    exact h'
  have hs (A : E × E →L[F] E) : Langlands.Endoscopy.Generic.TwistedCoordinates.Tangent e (fun z => c (A z)) A := by
    have h' : HasStrictFDerivAt (fun z => e.symm (c z)) (ContinuousLinearMap.id F E) (A 0) := by
      rw [map_zero]; exact h
    exact ⟨by simp only [map_zero,hc1], (c.continuousAt (by rw [map_zero]; exact hc0)).comp
      A.continuous.continuousAt, h'.comp 0 A.hasStrictFDerivAt⟩
  let A := ContinuousLinearMap.fst F E E
  let B := ContinuousLinearMap.snd F E E
  let w := fun z => c (A z) * c (B z)
  have hw : Langlands.Endoscopy.Generic.TwistedCoordinates.Tangent e w (A + B) := Langlands.Endoscopy.Generic.TwistedCoordinates.mul he (hs A) (hs B)
  have hi' : HasStrictFDerivAt (fun x => c.symm (e x)) (ContinuousLinearMap.id F E)
      (e.symm (w 0)) := by rw [hw.1, ← he.2.1,e.left_inv he.1]; exact hi
  have hsum : HasStrictFDerivAt (fun z => c.symm (w z)) (A + B) 0 := by
    apply (hi'.comp 0 hw.2.2).congr_of_eventuallyEq
    have ht' : w 0 ∈ e.target := by rw [hw.1, ← hc1]; exact ht
    filter_upwards [hw.2.1 (e.open_target.mem_nhds ht')] with z hz
    rw [e.right_inv hz]
  have hh := hsum.sub (A + B).hasStrictFDerivAt
  rw [sub_self] at hh
  exact hh

omit [CompleteSpace E] in
private theorem conjugate {e : OpenPartialHomeomorph E G} (he : ChartAddition F e) (s : G) :
    ∃ c : OpenPartialHomeomorph E G, ChartAddition F c ∧ c.source ⊆ e.source ∧
      ∀ z, c z = MulAut.conj s (e z) := by
  let a : G ≃ₜ G := { (MulAut.conj s).toEquiv with
    continuous_toFun := IsTopologicalGroup.continuous_conj s
    continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  let c := e.trans a.toOpenPartialHomeomorph
  refine ⟨c,⟨⟨he.1,Set.mem_univ _⟩,?_,?_⟩, fun _ hx => hx.1, fun _ => rfl⟩
  · change MulAut.conj s (e 0) = 1
    rw [he.2.1,map_one]
  · apply he.2.2.congr_of_eventuallyEq
    filter_upwards with z
    symm
    change e.symm (a.symm (MulAut.conj s (e z.1) * MulAut.conj s (e z.2))) - _ = _
    rw [← map_mul]
    exact congrArg (fun x => e.symm x - (z.1 + z.2)) (a.symm_apply_apply _)

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace F X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace F Y] [CompleteSpace Y]

/-- In the reference chart `e` the two moving factors of the twisted product
have linear arguments `A x` and `x - A x`. The ordinary chart `d` reads the
first moving factor directly. -/
theorem coordinates {e d : OpenPartialHomeomorph (X × Y) G} (he : ChartAddition F e)
    (hd : ChartAddition F d) (s : G) (b : G →* G) (A : X →L[F] X)
    (hx : ∀ᶠ x in 𝓝 0, d (x,0) = e (A x,0) ∧ (b (d (x,0)))⁻¹ = e (x - A x,0))
    (hy : ∀ᶠ y in 𝓝 0, d (0,y) = e (0,y)) :
    ∃ q r : OpenPartialHomeomorph (X × Y) G,
      ChartAddition F q ∧ ChartAddition F r ∧ MixedTranslation F q e ∧
      ∀ᶠ z : X × Y in 𝓝 0, q z = d (z.1,0) * d (0,z.2) * (b (d (z.1,0)))⁻¹ ∧
        r z = MulAut.conj s (d (z.1,0) * d (0,z.2)) := by
  let L := ContinuousLinearMap.fst F X Y
  let R := ContinuousLinearMap.snd F X Y
  let I := L.prod (0 : X × Y →L[F] Y)
  let J := (0 : X × Y →L[F] X).prod R
  let H := (A.comp L).prod (0 : X × Y →L[F] Y)
  have hIJ : I + J = ContinuousLinearMap.id F (X × Y) := by
    ext z <;> simp [I,J,L,R]
  have hr := Langlands.Endoscopy.Generic.TwistedCoordinates.mul hd
    (Langlands.Endoscopy.Generic.TwistedCoordinates.linear hd I)
    (Langlands.Endoscopy.Generic.TwistedCoordinates.linear hd J)
  rw [hIJ] at hr
  obtain ⟨r',hr',-,hrr⟩ := rechart hd hr
  obtain ⟨r,hra,hrs,hre⟩ := conjugate hr' s
  have hq := Langlands.Endoscopy.Generic.TwistedCoordinates.mul he
    (Langlands.Endoscopy.Generic.TwistedCoordinates.mul he
      (Langlands.Endoscopy.Generic.TwistedCoordinates.linear he H)
      (Langlands.Endoscopy.Generic.TwistedCoordinates.linear he J))
    (Langlands.Endoscopy.Generic.TwistedCoordinates.linear he (I - H))
  rw [show H + J + (I - H) = I + J by abel, hIJ] at hq
  obtain ⟨q,hqa,hm,hqe⟩ := rechart he hq
  refine ⟨q,r,hqa,hra,hm,?_⟩
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have hR : Tendsto R (𝓝 0) (𝓝 0) := by simpa using R.continuous.tendsto 0
  filter_upwards [q.open_source.mem_nhds hqa.1, r.open_source.mem_nhds hra.1,
    hL.eventually hx, hR.eventually hy] with z hz hz' hu hv
  rw [hqe z hz,hre z,hrr z (hrs hz')]
  refine ⟨?_,rfl⟩
  change e (A z.1,0) * e (0,z.2) * e (z.1 - A z.1, (0 : Y) - 0) = _
  change d (z.1,0) = _ ∧ (b (d (z.1,0)))⁻¹ = _ at hu
  change d (0,z.2) = _ at hv
  rw [sub_zero,hu.2,hu.1,hv]
  rfl

end Langlands.Endoscopy.Generic.Transverse
