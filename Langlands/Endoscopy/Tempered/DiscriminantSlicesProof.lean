import Langlands.Endoscopy.Tempered.DiscriminantSlicesStatement
import Langlands.Endoscopy.Tempered.SelfDualFrameProof
import Langlands.Endoscopy.Tempered.IncidentFrameProof
import Langlands.Endoscopy.Tempered.HomogeneousRayProof

/-! # A regular slice with the discriminant already in the orbit weight -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Filter NormedSpace Module Weighted

namespace DiscriminantSlices

variable (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
    [CompleteSpace F] {R : Type*} [NormedRing R] [NormedAlgebra F R] [CompleteSpace R]
    [FiniteDimensional F R]

include F in
omit [IsUltrametricDist F] [CompleteSpace R] in
private theorem exp_conj (u : Rˣ) (z : R) :
    exp (↑u * z * ↑u⁻¹) = ↑u * exp z * ↑u⁻¹ := by
  have h := UnitConjugation.map_exp_sub_one
    (MulSemiringAction.toAlgEquiv F R (ConjAct.toConjAct u)) z
  rw [map_sub, map_one, sub_left_inj] at h
  exact h.symm

private theorem restrictChart {G : Type*} [Group G] [TopologicalSpace G]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace F Y] [MulAction G Y]
    (i : Y →L[F] R) (ρ : G →* R) (e : OpenPartialHomeomorph Y G)
    (hi : Topology.IsEmbedding i) (hρ : Function.Injective ρ) (he : 0 ∈ e.source)
    (hexp : ∀ m ∈ e.source, ρ (e m) = exp (i m))
    (ha : ∀ (g : G) z, i (g • z) = ρ g * i z * ρ g⁻¹) :
    ∃ E : OpenPartialHomeomorph Y G, (⇑E : Y → G) = e ∧ 0 ∈ E.source ∧
      (∀ (u : G) z, z ∈ E.source → u • z ∈ E.source → E (u • z) = u * E z * u⁻¹) ∧
      ∀ w, ∀ z ∈ E.source, E z • w = w ↔ Commute (i z) (i w) := by
  obtain ⟨U, ho, h0, hu⟩ := AdjointSlices.exp_centralizer F (R := R)
  refine ⟨e.restrOpen (i ⁻¹' U) (ho.preimage i.continuous), rfl,
    ⟨he, show i 0 ∈ U by rwa [map_zero]⟩, ?_, ?_⟩
  · intro u z hz huz
    apply hρ
    change ρ (e (u • z)) = ρ (u * e z * u⁻¹)
    rw [map_mul, map_mul, hexp z hz.1, hexp _ huz.1, ha]
    exact exp_conj F (ρ.toHomUnits u) (i z)
  · intro w z hz
    change e z • w = w ↔ _
    rw [← hi.injective.eq_iff, ha, ← hu _ hz.2, ← hexp z hz.1]
    exact Units.mul_inv_eq_iff_eq_mul (ρ.toHomUnits (e z))

omit [IsUltrametricDist F] [CharZero F] [CompleteSpace F] in
private theorem column {J Y G : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup Y] [NormedSpace F Y] [Group G] [MulAction G Y]
    (C : Y → (J → F) →L[F] Y) (k : J → ℕ)
    (heq : ∀ (g : G) y v, g • C y v = C (g • y) v)
    (hdeg : ∀ (u : Fˣ) y v, C (u • y) v = C y (fun j => (u : F) ^ k j * v j))
    (u : Fˣ) (g : G) (y : Y) (i : J) :
    C (u • (g • y)) (Pi.basisFun F J i) = (u : F) ^ k i • (g • C y (Pi.basisFun F J i)) := by
  rw [hdeg, heq, ← map_smul]
  congr 1
  ext l
  by_cases h : l = i <;> simp [Pi.basisFun_apply, h]

end DiscriminantSlices

set_option maxHeartbeats 2000000 in
theorem discriminantSlices : DiscriminantSlicesStatement := by
  intro F _ _ _ _ _ _ G _ _ _ _ _ _ _ _ μ _ Y _ _ _ _ _ _ _ _ _ R _ _ _ _ ι ρ t e ψ β d dy
    J _ _ _ _ db _ χ C k s I O A D N Δ b X x hi hρ he he0 hex ha ht hd hβ hn hdy
    hD hN hA hfix hs hdim hcount hχ hinv hscale hX hcov hc heq hdeg hdiff hreg hr hlat hweight
  let : IsModuleTopology F Y := isModuleTopologyOfFiniteDimensional
  let : CompleteSpace Y := FiniteDimensional.complete F Y
  let : LocallyCompactSpace Y := locallyCompactSpace_of_finiteDimensional F Y
  let : Nonempty (Fin A.count) := ⟨⟨0,hcount⟩⟩
  obtain ⟨hz, B, L, hB, hBX, hfull, hL, hsmall, hdet⟩ :=
    homogeneousRay X s χ b C k hs hχ hinv hscale hX hcov heq hdeg
  obtain ⟨E, hE, hE0, hEeq, hstab⟩ :=
    DiscriminantSlices.restrictChart F ι ρ e hi hρ he hex ha
  obtain ⟨hsym,hact,hsk,hdc,hcoord,hker⟩ :=
    RowDiscriminantMass.traceFacts ι.toLinearMap ρ t β d hi.injective ht ha hd hβ
  have hk (w : Y) (hw : ∀ z, Commute (ι z) (ι w) ↔ z ∈ (C w).range) :
      (C w).range = LinearMap.ker (d w) := by
    ext z
    exact (hw z).symm.trans (hker w z)
  have hx (r : O) := hz _ (hfix r)
  refine sectionSlices A D s Δ N χ hD hN hA hinv (fun r l => (hx r).trans (hx l).symm)
    (fun n j l => (hBX n j).trans (hBX n l).symm) ?_
  intro r
  obtain ⟨q,hq,hqtop,hqk⟩ := hdiff r
  obtain ⟨η,hη,hcont,hright,hloc⟩ :=
    transverseSection ι ρ e (x r) (d (x r)).toContinuousLinearMap χ q hi he he0 hex ha
      (hd (x r)) hinv hq hqtop hqk.le
  have hlimB : Tendsto B atTop (𝓝 (χ (x r))) := by rwa [hx]
  obtain ⟨hlim,j,hj⟩ := raySection X s (x r) χ η B (hfix r) hinv (hscale _) hBX hlimB
    (.of_forall hfull) hη hcont hright ((hloc Set.univ univ_mem).mono fun _ ⟨g,_,hg⟩ => ⟨g,hg⟩)
  obtain ⟨m,hm⟩ := eventually_atTop.mp hj
  choose! g hg using hm
  let y := fun n => (s ^ 2) ^ n • ((g n)⁻¹ • X j)
  have hy : ∀ᶠ n in atTop, y n = η (B n) := eventually_atTop.mpr ⟨m,hg⟩
  have hyt : Tendsto y atTop (𝓝 (x r)) := hlim.congr' (hy.mono fun _ h => h.symm)
  have hinc : x r ∈ closure (Set.range (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X j))) :=
    mem_closure_of_tendsto hyt (.of_forall fun n => ⟨(n,g n),rfl⟩)
  obtain ⟨hnz,hmass,hw⟩ := hweight r j hinc
  obtain ⟨hinj,hnear⟩ := hreg r
  obtain ⟨hiX,hcomm,hfin,_⟩ := incidentFrame db (A.term j) ι ρ e C (x r)
    (fun n => (s ^ 2) ^ n) L hi he he0 hex ha hinj hc.continuousAt hnear
    (fun n => hL n (X j)) hinc
  have hkX := hk _ hcomm
  have hkx := hk (x r) hnear.self_of_nhds
  have hdimX : finrank F (Y ⧸ LinearMap.ker (d (X j))) = ∑ l, 2 * k l := by
    have h1 := hfin (d (X j)) (hd (X j))
    have h2 := (d (x r)).finrank_range_add_finrank_ker
    rw [hr, ← hkx, LinearMap.finrank_range_of_inj (f := (C (x r)).toLinearMap) hinj] at h2
    exact (Nat.add_right_cancel (h1.trans h2.symm)).trans hdim
  have hγ := RowDiscriminantMass.pullback_nondegenerate (C := (C (X j)).toLinearMap) hsym hn
    (hsk (X j)) hiX hkX hnz
  have hmX := ((selfDualFrame (A.term j) ι ρ e ψ β (d (X j)) hi he he0 hex
    (fun a => ha a (X j)) (hd (X j)) hsym hn (hsk (X j)) hnz).2
      (C (X j)).toLinearMap 1 hiX hkX).mp hmass
  obtain ⟨a,haX,hrel⟩ := discriminantMass ψ β d C (Pi.basisFun F J) k db (A.term j) e s 1
    hsym hn hact hsk hdc hc (fun p z => hcoord ((s ^ 2) ^ p.1) p.2⁻¹ (X j) z)
    (fun p => DiscriminantSlices.column F C k heq hdeg ((s ^ 2) ^ p.1) p.2⁻¹ (X j)) hdimX
    hnz hγ hmX
  obtain ⟨M,hMo,hMc,hmatch,hmM⟩ := hlat r
  let c := (dy.real (M : Set Y) : ℂ) / (db.real ((C (x r)) ⁻¹' (M : Set Y)) : ℂ)
  have hratio : a / c = (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (detModuloKernel (d (X j)))) : ℂ) := by
    have h := (hrel (x r) M hinc hinj (hnear.mono hk) hMo hMc (fun z => (hmatch z).trans
      (RowDiscriminantMass.mem_sup_iff (C := (C (x r)).toLinearMap) hkx M z))).2
    unfold c
    rw [hdy]
    rwa [one_mul] at h
  have hcentral : ∀ᶠ w in 𝓝 (x r), ∀ z ∈ E.source, E z • w = w ↔ z ∈ (C w).range := by
    filter_upwards [hnear] with w hw' z hz
    exact (hstab w z hz).trans (hw' z)
  obtain ⟨K,v,ho,hK,hv,hvol,hvol'⟩ := frameMass db (N r) (A.term j) E C s D.dim g L
    (a / c) c hE0 (by rw [hE, he0]) hEeq hcentral hinj hc.continuousAt hyt
    (.of_forall fun n => hL n (X j) (g n)) hsmall (by rw [hdim]; exact hdet) hmM.1
    (by rw [hE]; exact hmM.2) (by rw [hE, div_mul_cancel₀ _ hmM.1]; exact haX)
  refine ⟨K,η,j,a / c,v,ho,hK,hη,hloc K (ho.mem_nhds K.one_mem),?_,?_,hv,hvol,?_⟩
  · exact hlim.congr' (.of_forall fun n => congrArg η (hBX n j).symm)
  · rwa [hratio]
  · filter_upwards [hy,hvol'] with n hn hvn
    exact ⟨g n,hn.trans (congrArg η (hBX n j).symm),hvn⟩

end Langlands.Endoscopy.Tempered
