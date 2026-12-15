import Langlands.HarmonicAnalysis.Distribution.RenardHeckeCompactHaar
import Langlands.Representation.Jacquet.IwahoriContraction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic

/-! # Compact averages along an Iwahori contraction -/

noncomputable section
namespace Langlands.KazhdanPatterson.ContractingAverage

open MeasureTheory MeasureTheory.Measure Set Filter
open HarmonicAnalysis.Distribution.RenardHecke
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Probability Haar average of an ambient function on a compact subgroup. -/
def avg (H : Subgroup G) (hH : IsCompact (H : Set G)) (f : G → ℂ) : ℂ :=
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hH
  letI : MeasurableSpace H := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  ∫ x : H, f x ∂(haarMeasure ⊤)

private theorem flip (H : Subgroup G) (hH : IsCompact (H : Set G)) (f : G → ℂ) :
    avg H hH (fun x => f x⁻¹) = avg H hH f := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have := isProbabilityMeasure_haarMeasure_top (H := H)
  have := isInvInvariant_of_compact (haarMeasure (⊤ : TopologicalSpace.PositiveCompacts H))
  exact integral_inv_eq_self (fun y : H => f y.val) (haarMeasure ⊤)

private theorem shift {H : Subgroup G} (hH : IsCompact (H : Set G)) (f : G → ℂ)
    {a b : G} (ha : a ∈ H) (hb : b ∈ H) : avg H hH (fun x => f (a*x*b)) = avg H hH f := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have := isProbabilityMeasure_haarMeasure_top (H := H)
  have := isMulRightInvariant_of_compact (haarMeasure (⊤ : TopologicalSpace.PositiveCompacts H))
  exact (integral_mul_left_eq_self (μ := haarMeasure ⊤) (fun y : H => f (y.val*b)) ⟨a,ha⟩).trans
    (integral_mul_right_eq_self (fun y : H => f y.val) ⟨b,hb⟩)

variable [SecondCountableTopology G]

private theorem reduce {K H : Subgroup G} (hK : IsCompact (K : Set G)) (hH : IsCompact (H : Set G))
    (hle : H ≤ K) {f : G → ℂ} (hf : Continuous f)
    (hc : ∀ x ∈ K, avg H hH (fun y => f (x*y)) = avg H hH f) : avg K hK f = avg H hH f := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let : MeasurableSpace K := borel K
  let : MeasurableSpace H := borel H
  have : BorelSpace K := ⟨rfl⟩
  have : BorelSpace H := ⟨rfl⟩
  have := isProbabilityMeasure_haarMeasure_top (H := K)
  have := isProbabilityMeasure_haarMeasure_top (H := H)
  have := isMulRightInvariant_of_compact (haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K))
  let μ : Measure K := haarMeasure ⊤
  let ν : Measure H := haarMeasure ⊤
  have h (y : H) : (∫ x : K, f (x.val*y.val) ∂μ) = avg K hK f :=
    integral_mul_right_eq_self (μ := μ) (fun x : K => f x.val) ⟨y,hle y.property⟩
  have h' (x : K) : (∫ y : H, f (x.val*y.val) ∂ν) = avg H hH f := hc x x.property
  have hi : Continuous (Function.uncurry (fun (x : K) (y : H) => f (x.val*y.val))) :=
    hf.comp ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  have : SecondCountableTopology K := TopologicalSpace.secondCountableTopology_induced _ G Subtype.val
  have he := integral_integral_swap (μ := μ) (ν := ν)
    (f := fun (x : K) (y : H) => f (x.val*y.val)) (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simpa only [h,h',integral_const,probReal_univ,one_smul] using he.symm

variable [T2Space G]

private theorem shrink (g : G) (N : Subgroup G) (Z U : Set G) {f : G → ℂ} (hf : Continuous f)
    (hN : ∀ x ∈ N, g⁻¹ * x * g ∈ N) (hZ : ∀ z ∈ Z, g⁻¹ * z * g ∈ Z)
    (n : ℕ) (K : Subgroup G) (hK : IsCompact (K : Set G)) (hz : Z ⊆ K)
    (hd : ∀ x ∈ K, ∃ u ∈ K ⊓ N, ∃ z ∈ Z, x = u * z)
    (ha : ∀ u ∈ K ⊓ N, g * u * g⁻¹ ∈ K ⊓ N)
    (hs : ∀ u ∈ K ⊓ N, ∀ y ∈ K, f (u*y) = f (y*(g*u*g⁻¹)))
    (hu : ∀ u ∈ K ⊓ N, g^n * u * (g^n)⁻¹ ∈ U) :
    ∃ H : Subgroup G, ∃ hH : IsCompact (H : Set G), H ≤ K ∧ Z ⊆ H ∧
      avg K hK f = avg H hH f ∧ (∀ x ∈ H, ∃ u ∈ H ⊓ N, ∃ z ∈ Z, x = u * z) ∧
      (∀ u ∈ H ⊓ N, g * u * g⁻¹ ∈ H ⊓ N) ∧ (∀ u ∈ H ⊓ N, u ∈ U) := by
  induction n generalizing K with
  | zero => exact ⟨K,hK,le_rfl,hz,rfl,hd,ha,by simpa using hu⟩
  | succ n ih =>
    let H := K ⊓ K.comap (MulAut.conj g⁻¹).toMonoidHom
    have mem (x : G) : x ∈ H ↔ x ∈ K ∧ g⁻¹*x*g ∈ K := by
      change x ∈ K ∧ g⁻¹*x*(g⁻¹)⁻¹ ∈ K ↔ _
      rw [inv_inv]
    have hH : IsCompact (H : Set G) := by
      have e : (H : Set G) = (K : Set G) ∩ (fun x => g⁻¹*x*g) ⁻¹' K := Set.ext mem
      rw [e]
      exact hK.inter_right (hK.isClosed.preimage (by fun_prop))
    have le : H ≤ K := inf_le_left
    have hz' : Z ⊆ H := fun z h => (mem z).mpr ⟨hz h,hz (hZ z h)⟩
    have ha' (u : G) (h : u ∈ K ⊓ N) : g*u*g⁻¹ ∈ H ⊓ N :=
      ⟨(mem _).mpr ⟨(ha u h).1,by simpa [mul_assoc] using h.1⟩,(ha u h).2⟩
    have he : avg K hK f = avg H hH f := by
      apply reduce hK hH le hf
      intro x hx
      obtain ⟨u,hu',z,hz'',rfl⟩ := hd x hx
      have e : (fun y : H => f (u*z*y.val)) = (fun y : H => f (z*y.val*(g*u*g⁻¹))) := by
        funext y
        rw [mul_assoc, hs u hu' _ (K.mul_mem (hz hz'') (le y.property))]
      refine Eq.trans ?_ (shift hH f (hz' hz'') (ha' u hu').1)
      unfold avg
      exact integral_congr_ae (Eventually.of_forall (fun y => congrFun e y))
    have hd' : ∀ x ∈ H, ∃ u ∈ H ⊓ N, ∃ z ∈ Z, x = u * z := by
      intro x hx
      obtain ⟨u,hu',z,hz'',rfl⟩ := hd x (le hx)
      exact ⟨u,⟨by simpa using H.mul_mem hx (H.inv_mem (hz' hz'')),hu'.2⟩,z,hz'',rfl⟩
    have hu' (u : G) (h : u ∈ H ⊓ N) : g^n * u * (g^n)⁻¹ ∈ U := by
      have h' := hu (g⁻¹*u*g) ⟨((mem u).mp h.1).2,hN u h.2⟩
      rw [show g^n * u * (g^n)⁻¹ = g^(n+1) * (g⁻¹*u*g) * (g^(n+1))⁻¹ by group]
      exact h'
    obtain ⟨J,hJ,hj,zj,ej,dj,aj,uj⟩ := ih H hH hz' hd'
      (fun u h => ha' u ⟨le h.1,h.2⟩) (fun u h y hy => hs u ⟨le h.1,h.2⟩ y (le hy)) hu'
    exact ⟨J,hJ,hj.trans le,zj,he.trans ej,dj,aj,uj⟩

omit [SecondCountableTopology G] [T2Space G] in
private theorem small {f : G → ℂ} (hf : IsLocallyConstant f) {A : Set G} (hA : IsCompact A) :
    ∃ U ∈ 𝓝 (1 : G), ∀ o ∈ U, ∀ m ∈ A, ∀ u ∈ U, ∀ y ∈ A, f (o*m*u*y) = f (m*y) := by
  let a : (G × G) × (G × G) → G := fun p => p.1.1 * p.2.1 * p.1.2 * p.2.2
  let b : (G × G) × (G × G) → G := fun p => p.2.1 * p.2.2
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have ho : IsOpen {p | f (a p) = f (b p)} :=
    ((hf.comp_continuous ha).prodMk (hf.comp_continuous hb)) {q | q.1 = q.2}
  obtain ⟨V,W,hV,_,hv,hw,hs⟩ := generalized_tube_lemma (isCompact_singleton (x := ((1,1) : G × G)))
    (hA.prod hA) ho (by rintro ⟨p,q⟩ ⟨hp,_⟩; change p = (1,1) at hp; simp [hp,a,b])
  have hv' : ((1,1) : G × G) ∈ V := hv rfl
  obtain ⟨U,hU,T,hT,hUT⟩ := mem_nhds_prod_iff.mp (hV.mem_nhds hv')
  exact ⟨U ∩ T,inter_mem hU hT, fun o ho' m hm u hu y hy =>
    hs (a := ((o,u),(m,y))) ⟨hUT ⟨ho'.1,hu.2⟩,hw ⟨hm,hy⟩⟩⟩

open Jacquet

/-- A locally constant function invariant by conjugation under `K` has the same
average on `K * g` and on `(K ∩ M) * g` for a central Levi contraction. -/
theorem avg_eq_levi {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [SecondCountableTopology G] {K : OpenSubgroup G} {N M O : Subgroup G}
    (hK : IsCompact (K : Set G)) (hM : IsClosed (M : Set G)) (hMN : M ≤ Subgroup.normalizer N)
    (hMO : M ≤ Subgroup.normalizer O) {g : G} (hg : IsIwahoriContraction K N M O g)
    (hc : ∀ m ∈ M, g*m = m*g)
    (hu : ∀ L : OpenSubgroup G, ∃ s : ℕ, ∀ u ∈ K.toSubgroup ⊓ N, g^s*u*(g^s)⁻¹ ∈ L)
    {Φ : G → ℂ} (hl : IsLocallyConstant Φ) (hi : ∀ k ∈ K, ∀ x : G, Φ (k*x*k⁻¹) = Φ x) :
    avg K.toSubgroup hK (fun x => Φ (x*g)) =
      avg (K.toSubgroup ⊓ M) (hK.inter_right hM) (fun x => Φ (x*g)) := by
  let A := K.toSubgroup ⊓ M
  have hA : IsCompact (A : Set G) := hK.inter_right hM
  let f (x : G) := Φ (x*g)
  have hf : IsLocallyConstant f := hl.comp_continuous (continuous_id.mul continuous_const)
  obtain ⟨V,hV,hsmall⟩ := small hf hA
  obtain ⟨L,hL⟩ := NonarchimedeanGroup.is_nonarchimedean V hV
  obtain ⟨s,hs⟩ := hu L
  let Z : Set G := {z | ∃ m ∈ A, ∃ o ∈ K.toSubgroup ⊓ O, z = m*o}
  have hZ : ∀ z ∈ Z, g⁻¹ * z * g ∈ Z := by
    rintro _ ⟨m,hm,o,ho,rfl⟩
    exact ⟨_,hg.levi m hm,_,hg.lower o ho,by group⟩
  have hd : ∀ x ∈ K.toSubgroup, ∃ u ∈ K.toSubgroup ⊓ N, ∃ z ∈ Z, x = u*z := by
    intro x hx
    obtain ⟨o,ho,m,hm,u,hun,e⟩ := hg.factor x⁻¹ (K.inv_mem hx)
    exact ⟨u⁻¹,inv_mem hun,m⁻¹*o⁻¹,⟨_,inv_mem hm,_,inv_mem ho,rfl⟩,by rw [← inv_inv x,e]; group⟩
  have hslide (k : G) (hk : k ∈ K) (y : G) : f (k*y) = f (y*(g*k*g⁻¹)) := by
    unfold f
    rw [← hi k hk (y*(g*k*g⁻¹)*g)]
    congr 1
    group
  obtain ⟨H,hH,hHK,hZH,eH,dH,aH,uH⟩ := shrink g N Z (L : Set G) hf.continuous
    (fun x hx => (Subgroup.mem_normalizer_iff''.mp (hMN hg.mem_levi) x).mp hx) hZ s K.toSubgroup hK
    (by rintro _ ⟨m,hm,o,ho,rfl⟩; exact K.mul_mem hm.1 ho.1) hd hg.upper
    (fun u h y _ => hslide u h.1 y) hs
  have hAH : A ≤ H := fun m hm => hZH ⟨m,hm,1,one_mem _,(mul_one m).symm⟩
  have hOH : K.toSubgroup ⊓ O ≤ H := fun o ho => hZH ⟨1,one_mem _,o,ho,(one_mul o).symm⟩
  let W : Set G := {z | ∃ m ∈ A, ∃ u ∈ H ⊓ N, z = m*u}
  have hW : ∀ z ∈ W, (g⁻¹)⁻¹ * z * g⁻¹ ∈ W := by
    rintro _ ⟨m,hm,u,hun,rfl⟩
    exact ⟨m,hm,_,aH u hun,by rw [inv_inv,← mul_assoc,hc m hm.2]; group⟩
  have hd' : ∀ x ∈ H, ∃ o ∈ H ⊓ O, ∃ z ∈ W, x = o*z := by
    intro x hx
    obtain ⟨u,hun,_,⟨m,hm,o,ho,rfl⟩,e⟩ := dH x⁻¹ (H.inv_mem hx)
    exact ⟨o⁻¹,inv_mem (show o ∈ H ⊓ O from ⟨hOH ho,ho.2⟩),m⁻¹*u⁻¹,
      ⟨_,inv_mem hm,_,inv_mem hun,rfl⟩,by rw [← inv_inv x,e]; group⟩
  have ha (o : G) (ho : o ∈ H ⊓ O) : g⁻¹*o*(g⁻¹)⁻¹ ∈ H ⊓ O := by
    rw [inv_inv]
    have h := hg.lower o ⟨hHK ho.1,ho.2⟩
    exact ⟨hOH h,h.2⟩
  have hslide' (o : G) (ho : o ∈ H ⊓ O) (y : G) (_ : y ∈ H) :
      f (o*y)⁻¹ = f (y*(g⁻¹*o*(g⁻¹)⁻¹))⁻¹ := by
    rw [mul_inv_rev, mul_inv_rev (a := y), hslide _ (K.inv_mem (hHK (ha o ho).1))]
    congr 1
    group
  obtain ⟨r,hr⟩ := hg.contract L
  obtain ⟨J,hJ,hJH,hWJ,eJ,dJ,_,uJ⟩ := shrink g⁻¹ O W (L : Set G) (hf.continuous.comp continuous_inv)
    (fun x hx => (Subgroup.mem_normalizer_iff''.mp (hMO (M.inv_mem hg.mem_levi)) x).mp hx)
    hW r H hH (by rintro _ ⟨m,hm,u,hun,rfl⟩; exact H.mul_mem (hAH hm) hun.1) hd' ha hslide'
    (fun o ho => by rw [inv_pow,inv_inv]; exact hr o ⟨hHK ho.1,ho.2⟩)
  have hAJ : A ≤ J := fun m hm => hWJ ⟨m,hm,1,one_mem _,(mul_one m).symm⟩
  refine eH.trans ((flip H hH f).symm.trans (eJ.trans ((flip J hJ f).trans ?_)))
  apply reduce hJ hA hAJ hf.continuous
  intro x hx
  obtain ⟨o,ho,_,⟨m,hm,u,hun,rfl⟩,rfl⟩ := dJ x hx
  refine Eq.trans ?_ (shift hA f hm (A.one_mem))
  unfold avg
  apply integral_congr_ae
  filter_upwards with y
  simpa only [mul_one, mul_assoc] using
    hsmall o (hL (uJ o ho)) m hm u (hL (uH u hun)) y y.property

/-- Reduction of a compact coset average to the Levi under two uniform contractions. -/
def ContractingAverageStatement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
    [SecondCountableTopology G] {K : OpenSubgroup G} {N M O : Subgroup G}
    (hK : IsCompact (K : Set G)) (hM : IsClosed (M : Set G)),
    M ≤ Subgroup.normalizer N → M ≤ Subgroup.normalizer O →
    ∀ {g : G}, IsIwahoriContraction K N M O g → (∀ m ∈ M, g*m = m*g) →
    (∀ L : OpenSubgroup G, ∃ s : ℕ, ∀ u ∈ K.toSubgroup ⊓ N, g^s*u*(g^s)⁻¹ ∈ L) →
    ∀ {Φ : G → ℂ}, IsLocallyConstant Φ → (∀ k ∈ K, ∀ x : G, Φ (k*x*k⁻¹) = Φ x) →
    avg K.toSubgroup hK (fun x => Φ (x*g)) =
      avg (K.toSubgroup ⊓ M) (hK.inter_right hM) (fun x => Φ (x*g))

theorem contractingAverage : ContractingAverageStatement := by
  intro G _ _ _ _ _ K N M O hK hM hMN hMO g hg hc hu Φ hl hi
  exact avg_eq_levi hK hM hMN hMO hg hc hu hl hi


end Langlands.KazhdanPatterson.ContractingAverage
