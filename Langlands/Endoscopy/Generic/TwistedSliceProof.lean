import Langlands.Endoscopy.Generic.TwistedSlice
import Langlands.Endoscopy.Generic.TwistedSeparationProof
import Langlands.Endoscopy.Generic.TwistedSubmersionProof
import Langlands.Endoscopy.Generic.StrictDensityProof
import Langlands.Endoscopy.Generic.FiberChartsProof

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Filter
open scoped _root_.Topology

universe g h f k

namespace TwistedSlice

private theorem translate {F : Type f} [NontriviallyNormedField F]
    {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [IsUltrametricDist E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
    (ω : Measure E) [ω.IsAddHaarMeasure] (α : Measure L) [α.IsMulLeftInvariant]
    (e : OpenPartialHomeomorph E L) (he : ChartDensity ω α e) (he0 : e 0 = 1)
    (u : E → L) (A : E ≃L[F] E) (ha : LeftDerivative e u A)
    (P : L ≃ₜ L) (hp : MeasurePreserving P α α) :
    ∃ d : OpenPartialHomeomorph E L, 0 ∈ d.source ∧ Set.EqOn d (P ∘ u) d.source ∧
      ∀ K ⊆ d.source, IsCompact K →
        (addEquivAddHaarChar A.toContinuousAddEquiv : ℝ) * ω.real K = α.real (d '' K) := by
  let Q := (Homeomorph.mulLeft (u 0)).trans P
  let t := e.trans Q.toOpenPartialHomeomorph
  have hQ : MeasurePreserving Q α α := hp.comp (measurePreserving_mul_left α (u 0))
  have ht : ChartDensity ω α t := by
    obtain ⟨hz, U, hu, hv⟩ := he
    refine ⟨⟨hz, Set.mem_univ _⟩, U, hu, ?_⟩
    intro K hk hK
    have h := hQ.measure_preimage_emb Q.measurableEmbedding (Q '' (e '' K))
    rw [Set.preimage_image_eq _ Q.injective, hv K hk hK, Set.image_image] at h
    exact h.symm
  have hr : ChartDensity ω ω (OpenPartialHomeomorph.refl E) := by
    refine ⟨Set.mem_univ _, Set.univ, univ_mem, ?_⟩
    intro K _ _
    exact congrArg ω (Set.image_id K)
  apply strictDensity ω ω α (OpenPartialHomeomorph.refl E) t (P ∘ u) A hr ht
  · change P (u 0) = P (u 0 * e 0)
    rw [he0, mul_one]
  · exact P.continuous.continuousAt.comp ha.1
  · change HasStrictFDerivAt (fun z => e.symm ((u 0)⁻¹ * P.symm (P (u z)))) _ _
    simpa only [P.symm_apply_apply] using ha.2

variable {G : Type g} [Group G] {H : Type h} [Group H] {S T : Type}

private theorem twisted_eq (θ : MulAut G) (ι : H →* G) (h : ∀ j, θ (ι j) = ι j)
    (g x : G) (y k : H) :
    g * (x * ι k) * ι (k⁻¹ * y * k) * (θ (g * (x * ι k)))⁻¹ =
      g * (x * ι y * (θ x)⁻¹) * (θ g)⁻¹ := by
  simp only [map_mul, map_inv, h]
  group

private theorem action_iff (θ : MulAut G) (ι : H →* G) (hi : Function.Injective ι)
    (g : G) (c : S → G × H) (b : T → H) (u v : S × T) (j : H)
    (hinj : (sliceTarget θ ι c b u).1 = (sliceTarget θ ι c b v).1 → u.1 = v.1)
    (h : ∀ j, θ (ι j) = ι j) :
    let x := sliceSource ι c b u
    let y := sliceSource ι c b v
    let q := sliceTarget θ ι c b u
    let r := sliceTarget θ ι c b v
    (g * x.1 * ι j, j⁻¹ * x.2 * j) = (g * y.1, y.2) ↔
      (g * r.1 * (θ g)⁻¹, r.2) = (g * q.1 * (θ g)⁻¹, q.2 * j) := by
  intro x y q r
  have eq (z : S × T) :
      let a := sliceSource ι c b z
      g * a.1 * ι a.2 * (θ (g * a.1))⁻¹ = g * (sliceTarget θ ι c b z).1 * (θ g)⁻¹ :=
    twisted_eq θ ι h _ _ _ _
  constructor
  · intro he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have ht : g * r.1 * (θ g)⁻¹ = g * q.1 * (θ g)⁻¹ := by
      calc
        _ = g * y.1 * ι y.2 * (θ (g * y.1))⁻¹ := (eq v).symm
        _ = g * x.1 * ι x.2 * (θ (g * x.1))⁻¹ := by
          rw [← h1, ← h2]
          simp only [map_mul, map_inv, h]
          group
        _ = _ := eq u
    have huv := hinj (mul_left_cancel (mul_right_cancel ht.symm))
    refine Prod.ext ht ?_
    change b v.2 = b u.2 * j
    change g * ((c u.1).1 * ι (b u.2)) * ι j = g * ((c v.1).1 * ι (b v.2)) at h1
    rw [huv, mul_assoc, mul_assoc (c v.1).1, ← map_mul] at h1
    exact hi (mul_left_cancel (mul_left_cancel h1.symm))
  · intro he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have huv := hinj (mul_left_cancel (mul_right_cancel h1.symm))
    change b v.2 = b u.2 * j at h2
    dsimp only [x, y, sliceSource]
    rw [huv, h2, map_mul, mul_inv_rev]
    exact Prod.ext (by simp [mul_assoc]) (by simp [mul_assoc])

private theorem transfer {E L : Type*} [TopologicalSpace E] [TopologicalSpace L]
    [MeasurableSpace E] [MeasurableSpace L] (ω : Measure E) (α : Measure L)
    (d t : OpenPartialHomeomorph E L) {a b δ : ℝ}
    (hd : ∀ K ⊆ d.source, IsCompact K → a * ω.real K = α.real (d '' K))
    (ht : ∀ K ⊆ t.source, IsCompact K → b * ω.real K = α.real (t '' K))
    (hab : δ * a = b) (K : Set L) (hc : IsCompact K) (hk : K ⊆ (d.symm.trans t).source) :
    δ * α.real K = α.real ((d.symm.trans t) '' K) := by
  have hdK : K ⊆ d.target := fun _ h => (hk h).1
  have hL := hc.image_of_continuousOn (d.continuousOn_symm.mono hdK)
  have h := hd (d.symm '' K) (Set.image_subset_iff.mpr fun _ h => d.map_target (hdK h)) hL
  rw [show d '' d.symm '' K = K from d.toPartialEquiv.image_symm_image_of_subset_target hdK] at h
  rw [← h, ← mul_assoc, hab, ht (d.symm '' K) (Set.image_subset_iff.mpr fun _ h => (hk h).2) hL,
    Set.image_image]
  rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]
  [TopologicalSpace S] [Zero S] [TopologicalSpace T] [Zero T]

private theorem chart (θ : MulAut G) (ι : H →* G) (hi : Function.Injective ι)
    (h : ∀ j, θ (ι j) = ι j) (V : Set H) (ho : IsOpen V) (g : G) (m : H) (hm : m ∈ V)
    (c : S → G × H) (b : T → H) (hc : c 0 = (1,m)) (hb : b 0 = 1)
    (d t : OpenPartialHomeomorph (S × T) (G × H)) (hd : 0 ∈ d.source) (ht : 0 ∈ t.source)
    (hd' : Set.EqOn d ((Homeomorph.mulLeft (g,(1 : H))) ∘ sliceSource ι c b) d.source)
    (ht' : Set.EqOn t (((Homeomorph.mulLeft (g,(1 : H))).trans
      (Homeomorph.mulRight ((θ g)⁻¹,(1 : H)))) ∘ sliceTarget θ ι c b) t.source) :
    ∃ r : OpenPartialHomeomorph (G × H) (G × H), (g,m) ∈ r.source ∧
      r.source ⊆ Set.univ ×ˢ V ∧
      (∀ z ∈ r.source, (r z).1 = z.1 * ι z.2 * (θ z.1)⁻¹) ∧
      (∀ z ∈ r.source, ∀ z' ∈ r.source, ∀ j : H,
        (z.1 * ι j, j⁻¹ * z.2 * j) = z' ↔ r z' = ((r z).1,(r z).2 * j)) ∧
      r.source ⊆ (d.symm.trans t).source ∧ (r : G × H → G × H) = (d.symm.trans t) := by
  have src (u) (hu : u ∈ d.source) :
      d u = (g * (sliceSource ι c b u).1, (sliceSource ι c b u).2) := by
    rw [hd' hu]
    exact Prod.ext rfl (one_mul _)
  have tgt (u) (hu : u ∈ t.source) :
      t u = (g * (sliceTarget θ ι c b u).1 * (θ g)⁻¹, b u.2) := by
    rw [ht' hu]
    refine Prod.ext rfl ?_
    change 1 * b u.2 * 1 = _
    simp
  have hz : d 0 = (g,m) := by simp [src 0 hd, sliceSource, hc, hb]
  have hi0 : d.symm (g,m) = 0 := by rw [← hz, d.left_inv hd]
  have htg : (g,m) ∈ d.target := hz ▸ d.map_source hd
  let W : Set (G × H) := (Set.univ ×ˢ V) ∩ (d.target ∩ d.symm ⁻¹'
    ((fun u : S × T => (u.1,(0 : T))) ⁻¹' t.source))
  have hw : IsOpen W := (isOpen_univ.prod ho).inter (d.isOpen_inter_preimage_symm
    (t.open_source.preimage (continuous_fst.prodMk continuous_const)))
  let r := (d.symm.trans t).restrOpen W hw
  have hr (z) (hz : z ∈ r.source) : d (d.symm z) = z := d.right_inv hz.1.1
  have hu (z) (hz : z ∈ r.source) : d.symm z ∈ d.source := d.map_target hz.1.1
  refine ⟨r, ⟨⟨htg, show d.symm (g,m) ∈ t.source by rw [hi0]; exact ht⟩,
    ⟨Set.mem_univ _, hm⟩, htg, ?_⟩, fun _ h => h.2.1, ?_, ?_, fun _ h => h.1, rfl⟩
  · change ((d.symm (g,m)).1,(0 : T)) ∈ t.source
    rw [hi0]
    exact ht
  · intro z hz
    change (t (d.symm z)).1 = _
    rw [tgt (d.symm z) hz.1.2, ← hr z hz, d.left_inv (hu z hz), src _ (hu z hz)]
    exact (twisted_eq θ ι h _ _ _ _).symm
  · intro z hz z' hz' j
    let u := d.symm z
    let v := d.symm z'
    have hinj : (sliceTarget θ ι c b u).1 = (sliceTarget θ ι c b v).1 → u.1 = v.1 := by
      intro hh
      have hu0 : (u.1, (0 : T)) ∈ t.source := hz.2.2.2
      have hv0 : (v.1, (0 : T)) ∈ t.source := hz'.2.2.2
      have he : t (u.1, (0 : T)) = t (v.1, (0 : T)) := by
        rw [tgt _ hu0, tgt _ hv0]
        exact Prod.ext (congrArg (fun x => g * x * (θ g)⁻¹) hh) rfl
      exact Prod.mk.inj (t.injOn hu0 hv0 he) |>.1
    have hzu : d u = z := hr z hz
    have hzv : d v = z' := hr z' hz'
    change _ ↔ t v = ((t u).1, (t u).2 * j)
    rw [tgt u hz.1.2, tgt v hz'.1.2]
    rw [src u (hu z hz)] at hzu
    rw [src v (hu z' hz')] at hzv
    rw [← hzu, ← hzv]
    exact action_iff θ ι hi g c b u v j hinj h

end TwistedSlice

open TwistedSlice in
theorem twistedSlice : TwistedSliceStatement.{g,h,f,k} := by
  intro G _ _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ μ _ _ ν _ _ θ ι V δ F _ K _ _ _ _ n ρ
    S T _ _ _ _ _ _ _ _ _ _ ω _ e he he0 hθ hθ₂ hι hi hf hρ hs hv hv' hδ h
  have hfix (j) : θ (ι j) = ι j := (hf _).mpr ⟨j, rfl⟩
  have sep := (twistedSeparation θ ι V K ρ hθ₂ hi hf hρ hs).2
  apply twistedSubmersion μ ν θ ι V δ hθ hι hfix hv hv' hδ sep
  apply fiberCharts
  rintro ⟨g, m⟩ hm
  obtain ⟨c, b, A, B, hc, hb, ha, hb', hab⟩ := h m hm.2
  let P := Homeomorph.mulLeft (g,(1 : H))
  let Q := P.trans (Homeomorph.mulRight ((θ g)⁻¹,(1 : H)))
  have hp : MeasurePreserving P (μ.prod ν) (μ.prod ν) :=
    (measurePreserving_mul_left μ g).prod (measurePreserving_mul_left ν 1)
  have hq : MeasurePreserving Q (μ.prod ν) (μ.prod ν) :=
    ((measurePreserving_mul_right μ (θ g)⁻¹).prod (measurePreserving_mul_right ν 1)).comp hp
  let : IsUltrametricDist (S × T) := ⟨fun x y z => by
    simpa only [Prod.dist_eq, max_assoc, max_comm, max_left_comm] using
      max_le_max (dist_triangle_max x.1 y.1 z.1) (dist_triangle_max x.2 y.2 z.2)⟩
  obtain ⟨d, hd, hd', hdv⟩ := TwistedSlice.translate ω (μ.prod ν) e he he0 _ A ha P hp
  obtain ⟨t, ht, ht', htv⟩ := TwistedSlice.translate ω (μ.prod ν) e he he0 _ B hb' Q hq
  obtain ⟨r, hr, hr', hproj, hact, hsub, hrt⟩ :=
    chart θ ι hi hfix V hv.isOpen g m hm.2 c b hc hb d t hd ht hd' ht'
  refine ⟨r, hr, hr', hproj, hact, ?_⟩
  intro W _ hw hW
  rw [hrt]
  exact transfer ω (μ.prod ν) d t hdv htv hab W hw (hW.trans hsub)

end Langlands.Endoscopy.Generic
