import Langlands.Stabilization.Local.WeightedPadic.OrbitChambers
import Langlands.Stabilization.Local.WeightedPadic.PacketKernelAdjunctionProof
import Langlands.Stabilization.Local.WeightedReal.RealProductProof

/-! # From ordinary character integrals to packet estimates -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open GMFamily Endoscopy.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

open Langlands.Stabilization.Local.Weighted

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}
  {τ : TemperedOmega.{u} M}

namespace ChamberProduct

variable (B : ChamberProduct X M L τ)

private theorem regular_neBot (Q : ↥(faces B.R B.a)) :
    (𝓝[weightRegular (leviRoots B.R Q) B.a] 0).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular
    (isRootSet_leviRoots B.roots Q.2)
    (isLeviSpace_leviRoots_of_mem_faces B.roots B.levi Q.2) 0)

private theorem face_limit (Q : ↥(faces B.R B.a)) (h : SchwartzBruhat (rationalPoints X.G)) :
    Tendsto (cQM B.R B.a (fun P z => B.c P z h) Q)
      (𝓝[weightRegular (leviRoots B.R Q) B.a] 0)
      (𝓝 (familyZeroValue (leviRoots B.R Q) B.a (fun S z => B.c (Q.val ∪ S) z h))) :=
  WeightedReal.PrimeProduct.family_limit (isRootSet_leviRoots B.roots Q.2)
    (isLeviSpace_leviRoots_of_mem_faces B.roots B.levi Q.2)
    (isFamily_union B.roots Q.2 (B.family h))

private def faceFactor (Q : ↥(faces B.R B.a)) : Distribution (rationalPoints X.G) where
  toFun h := familyZeroValue (leviRoots B.R Q) B.a (fun S z => B.c (Q.val ∪ S) z h)
  map_add' h g := by
    have := B.regular_neBot Q
    refine tendsto_nhds_unique (B.face_limit Q (h + g)) (((B.face_limit Q h).add
      (B.face_limit Q g)).congr fun z => ?_)
    simp only [cQM, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' w h := by
    have := B.regular_neBot Q
    refine tendsto_nhds_unique (B.face_limit Q (w • h)) (((B.face_limit Q h).const_mul w).congr
      fun z => ?_)
    simp only [cQM, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem prime_limit (Q : ↥(faces B.R B.a)) (f : SchwartzBruhat (rationalPoints X.G)) :
    Tendsto (fun z => star (dPrime B.R B.a (fun P y => star (B.d P y f)) Q z))
      (𝓝[primeRegular B.R B.a Q] 0)
      (𝓝 (star (comparisonPrime B.R B.a (fun P y => star (B.d P y f)) Q))) :=
  (WeightedReal.primeExtension B.R B.a _ B.roots B.levi (B.dual f) Q Q.2).2.2.2.star

private def primeFactor (Q : ↥(faces B.R B.a)) : Distribution (rationalPoints X.G) where
  toFun f := star (comparisonPrime B.R B.a (fun P z => star (B.d P z f)) Q)
  map_add' f g := by
    have := (WeightedReal.primeExtension B.R B.a _ B.roots B.levi (B.dual f) Q Q.2).2.1
    refine tendsto_nhds_unique (B.prime_limit Q (f + g)) (((B.prime_limit Q f).add
      (B.prime_limit Q g)).congr fun z => ?_)
    unfold dPrime
    rw [← star_add, ← Finset.sum_add_distrib (s := (faces B.R B.a).filter (· ⊆ Q.val))]
    apply congrArg star
    apply Finset.sum_congr rfl
    intro S _
    unfold famRestrict
    split <;> simp [mul_add, add_mul]
  map_smul' w f := by
    have := (WeightedReal.primeExtension B.R B.a _ B.roots B.levi (B.dual f) Q Q.2).2.1
    refine tendsto_nhds_unique (B.prime_limit Q (w • f)) (((B.prime_limit Q f).const_mul w).congr
      fun z => ?_)
    simp only [dPrime, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold famRestrict
    split <;> simp [smul_eq_mul]
    ring

private theorem prime_empty (Q : ↥(faces B.R B.a)) (hQ : Q.val = ∅) :
    B.primeFactor Q = τ.trace.comp (L.L.chart.constantTest X.D.ω X.D.continuous) := by
  have hs : (faces B.R B.a).filter (· ⊆ Q.val) = {Q.val} := by
    ext S
    simp only [Finset.mem_filter, hQ, Finset.subset_empty, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ empty_mem_faces B.R B.a, h⟩⟩
  have hr : 0 ∈ primeRegular B.R B.a Q := by
    intro S hS
    rw [hs, Finset.mem_singleton] at hS
    subst S
    simp [hQ, thetaHat_empty, theta_empty]
  obtain ⟨p,hp⟩ := exists_isRegular B.R B.a
  have hP : ∃ P ∈ parabolics B.R B.a, Q.val ⊆ P := by
    refine ⟨posSet B.R p, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.filter_subset _ _), p, hp, rfl⟩, ?_⟩
    rw [hQ]
    exact Finset.empty_subset _
  apply LinearMap.ext
  intro f
  have ht := (B.prime_limit Q f).mono_left (pure_le_nhdsWithin hr)
  refine (tendsto_nhds_unique ht (tendsto_pure_nhds _ _)).trans ?_
  rw [dPrime, hs, Finset.sum_singleton, famRestrict, dite_eq_left hP]
  have hz : paramProj B.a (faceSpace B.R B.a Q.val) 0 = 0 := by ext; rfl
  rw [hz, B.trace _ hP.choose_spec.1]
  simp [hQ, thetaHat_empty, theta_empty]

private theorem factor {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (p : V →ₗ[ℂ] W) (q : V →ₗ[ℂ] ℂ) (h : ∀ v, p v = 0 → q v = 0) :
    ∃ w : W →ₗ[ℂ] ℂ, q = w.comp p := by
  have hk : p.ker ≤ q.ker := fun v hv => LinearMap.mem_ker.mpr (h v (LinearMap.mem_ker.mp hv))
  obtain ⟨w, hw⟩ := ((p.ker.liftQ q hk).comp p.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨w, LinearMap.ext fun v => ?_⟩
  change q v = (w.comp p.range.subtype) ⟨p v, LinearMap.mem_range_self p v⟩
  rw [hw, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

private theorem descent (w : ℂ) (Q : ↥(faces B.R B.a)) :
    B.primeFactor Q = τ.trace.comp (L.L.chart.constantTest X.D.ω X.D.continuous) ∨
      ∃ (N : SourceSpace F) (D : SourceLevi X N), D.L.IsProper ∧
        ∃ a : Distribution (rationalPoints N.G),
          w • B.faceFactor Q = a.comp (D.L.chart.constantTest X.D.ω X.D.continuous) := by
  by_cases hQ : Q.val = ∅
  · exact Or.inl (B.prime_empty Q hQ)
  obtain ⟨N,D,hd,hz⟩ := B.face Q Q.2 hQ
  refine Or.inr ⟨N,D,hd,factor _ _ (fun h hh => ?_)⟩
  have := B.regular_neBot Q
  have he : B.faceFactor Q h = 0 := tendsto_nhds_unique (B.face_limit Q h) (hz h hh)
  rw [LinearMap.smul_apply, he, smul_zero]

private theorem split_value (w : ℂ) (h f : SchwartzBruhat (rationalPoints X.G)) :
    star (w * B.value h f) = ∑ Q : ↥(faces B.R B.a),
      star ((w • B.faceFactor Q) h) * B.primeFactor Q f := by
  rw [value, (WeightedReal.realProduct B.R B.a _ _ B.roots B.levi (B.family h) (B.dual f)).1,
    ← Finset.sum_attach (faces B.R B.a), Finset.mul_sum, star_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, star_mul']
  rfl

private theorem invisible (h f : SchwartzBruhat (rationalPoints X.G))
    (hz : ∀ P z, B.c P z h = 0) : B.value h f = 0 := by
  have ht : (𝓝[weightRegular B.R B.a] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (dense_weightRegular B.roots B.levi 0)
  unfold value familyZeroValue
  apply Tendsto.limUnder_eq
  exact tendsto_const_nhds.congr (fun z => by simp [cM, familyMul, hz])

end ChamberProduct

private def OrbitTerm.fiber (A : OrbitTerm.{u} X) (w : ℂ) : Fiber.{u} X where
  T := A.T
  dm := A.dm
  M := A.M
  L := A.L
  admissible := A.admissible
  τ := A.τ
  pair t h f := star (w * (A.product t).value h f)
  continuous h f := (continuous_const.mul (A.continuous h f)).star
  tensor t := by
    let B := A.product t
    let e := (Fintype.equivFin ↥(faces B.R B.a)).symm
    refine ⟨_, fun j => w • B.faceFactor (e j), fun j => B.primeFactor (e j),
      fun h f => ?_, fun j => B.descent w (e j)⟩
    exact (B.split_value w h f).trans (e.sum_comp
      (fun Q => star ((w • B.faceFactor Q) h) * B.primeFactor Q f)).symm

open MvPolynomial in
private theorem scale_expansion {Λ : Type} [AddCommGroup Λ] {v : Λ} {J : ℕ → Λ → ℂ} {z : ℂ}
    (w : ℂ) (h : LatticeExpansion v J z) :
    LatticeExpansion v (fun k y => star (w * J k y)) (star (w * z)) := by
  obtain ⟨c, hc, hk⟩ := h
  refine ⟨fun k => star (w * c k), (hc.const_mul w).star, fun k => ?_⟩
  obtain ⟨d, Y, p, n, χ, Q, hp, hχ, hE⟩ := hk k
  let Z : Λ →+ (Fin d → ℂ) :=
    { toFun := fun y => (starRingEnd ℂ) ∘ Y y
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
  let A (q : MvPolynomial (Fin d) ℂ) := C (star w) * MvPolynomial.map (starRingEnd ℂ) q
  let ψ := fun i => (starRingEnd ℂ).toMonoidHom.compAddChar (χ i)
  have he (a : Fin d → ℂ) (q : MvPolynomial (Fin d) ℂ) :
      eval ((starRingEnd ℂ) ∘ a) (A q) = star w * star (eval a q) := by
    unfold A
    rw [map_mul, eval_C, ← MvPolynomial.map_eval]
    rfl
  refine ⟨d,Z,A p,n,ψ,fun i => A (Q i),?_,?_,fun x => ?_⟩
  · have e := he 0 p
    rw [show (starRingEnd ℂ) ∘ (0 : Fin d → ℂ) = 0 by ext; simp, hp, ← star_mul'] at e
    exact e
  · intro i hi
    apply hχ i
    ext y
    have e : star (χ i y) = 1 := DFunLike.congr_fun hi y
    simpa using congrArg star e
  · have ht := ((hE x).const_mul w).star
    rw [mul_zero, star_zero] at ht
    refine ht.congr fun m => ?_
    dsimp only
    rw [mul_sub, star_sub, mul_add, star_add, star_mul' w (eval _ _), Finset.mul_sum, star_sum]
    congr 2
    · exact (he _ _).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      change _ = star (χ i _) * eval ((starRingEnd ℂ) ∘ Y _) (A (Q i))
      rw [he, star_mul', star_mul']
      ring

open scoped ComplexConjugate

private theorem scale_integral {U : Type} [MeasurableSpace U] (vol : Measure U) (w : ℂ)
    (f : U → ℂ) : (∫ x, star (w * f x) ∂vol) = star (w * ∫ x, f x ∂vol) := by
  change (∫ x, conj (w * f x) ∂vol) = conj (w * ∫ x, f x ∂vol)
  rw [integral_conj, integral_const_mul]

private theorem pull_cut {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (e : U ≃ᵐ V) (vol : Measure U) (w : ℂ) (H : V → ℂ) (K : U → ℂ)
    (he : ∀ q, K q = star (w * H (e q))) (a : V → ℂ)
    (ha : Integrable (fun q => a q * H q) (vol.map e)) :
    Integrable (fun q => star (a (e q)) * K q) vol ∧
    (∫ q, star (a (e q)) * K q ∂vol) = star (w * ∫ q, a q * H q ∂vol.map e) := by
  have hf : (fun q => star (a (e q)) * K q) = fun q => star (w * (a (e q) * H (e q))) := by
    funext q
    rw [he, ← star_mul']
    congr 1
    ring
  rw [hf, integral_map_equiv e (fun q => a q * H q)]
  exact ⟨(@RCLike.conjLIE ℂ _).integrable_comp_iff.mpr
    (((integrable_map_equiv e _).mp ha).const_mul w), scale_integral vol w _⟩

open HarishChandraSchwartz HarishChandraSchwartz.RationalSemistandard
open HarishChandraSchwartz.RationalSourceFourierData RationalSemistandard.FourierInversion
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

private theorem packet_data (P : Projection X) (hp : IsPacket X P) :
    ∃ (s : RationalSourceFourierData.{0,0} X.G)
      (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar)
      (w : ℂ), ∀ h, (¬P.visible h → s.fourierFamily (rationalSchwartzOfTestFunction
        s.compact.isOpen s.compact_isCompact s.iwasawa s.embedding h) t = 0) ∧
        ∀ y, P.value h y = w * orbitCharacter X s t h y := by
  obtain ⟨s,t,hs⟩ := hp
  refine ⟨s,t,(GlobalSynthesis.sourceWeight s.reductive s.comparison.presentation
    s.compact s.compact_isCompact t.1 : ℂ),fun h => ?_⟩
  obtain ⟨ψ,hψ,hv,hp⟩ := hs h
  refine ⟨fun hn => hψ.symm.trans (not_ne_iff.mp fun h => hn (hv.mpr h)), fun y => ?_⟩
  let := sourceAmbientHaar_isMulRightInvariant s.reductive s.compact_isCompact
  let g := rationalSchwartzOfTestFunction s.compact.isOpen s.compact_isCompact s.iwasawa s.embedding h
  have hm : s.fourierFamily g t ∈ rationalSemistandardThetaComponentSpace.{0,0}
      s.centerInclusion s.splitComponent s.quotientHaar s.compactData t := hψ ▸ ψ.property
  have he : ψ = ⟨s.fourierFamily g t,hm⟩ := Subtype.ext hψ
  rw [hp, he, Pi.smul_apply, smul_eq_mul]
  apply congrArg (_ * ·)
  exact componentPacket_eq_characterOrbitIntegral s.reductive s.maximal s.generic
    s.compact_isCompact s.iwasawa s.embedding s.squareIntegrableWeight s.centerInclusion
    s.splitComponent s.quotientHaar s.compactData s.normalization s.tempered s.comparison
    s.finiteIndex s.packets t (OrbitSelection.choose _ _ _ t) g hm y

/-- Restore the packet weight and order of tests, then split each chamber product. -/
theorem orbitChamberReduction : OrbitChamberReduction.{u} := by
  intro hC F _ _ _ _ _ X hX
  obtain ⟨S,le,m,hS,Λ,inst,v,cut,hcut,horbit⟩ := hC X hX
  let : MeasurableSpace (rationalPoints X.G ⧸ S) := borel _
  let : BorelSpace (rationalPoints X.G ⧸ S) := ⟨rfl⟩
  let e := Induction.quotientInversion S
  let κ := fun k x q => star (cut k x (e q))
  refine ⟨S,le,m,hS,Λ,inst,v,κ,?_,?_⟩
  · intro k x C hc
    filter_upwards [hcut k x C hc] with n hn
    intro q hq
    exact (congrArg star (hn q hq)).trans (star_one ℂ)
  intro P hp
  obtain ⟨s,t,w,hs⟩ := packet_data P hp
  obtain ⟨n,B,hB⟩ := horbit s t
  refine ⟨n,fun i => (B i).fiber w, fun h f => ?_⟩
  let H := fun q : rationalPoints X.G ⧸ S => ∫ y, star (f y) *
    ((X.D.ω q.out : ℂ) * orbitCharacter X s t h ((rationalTwist X.α).conj q.out y)) ∂X.D.dg
  let K := fun q => ∫ y, packetKernel X P h f (leftQuotientProjection le q) y ∂X.D.dg
  obtain ⟨hint,hzero,hasym⟩ := hB h f
  obtain ⟨hi,hadj⟩ := packetKernelAdjunction X hX P hp h f
  obtain ⟨A,_,hA,hK,_⟩ := hadj S le m
  have ha (q : rationalPoints X.G ⧸ S) : A q = w * H q := by
    have he : QuotientGroup.mk q.out = q := Quotient.out_eq q
    refine (congrArg A he.symm).trans ((hA q.out).trans ?_)
    unfold H
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [(hs h).2]
    ring
  have he (q) : K q = star (w * H (e q)) := (hK q).trans (congrArg star (ha (e q)))
  have htr (k x) := pull_cut e.toMeasurableEquiv m.ν w H K he (cut k x) (hint k x)
  refine ⟨fun q => hi _,fun k x => (htr k x).1,?_,?_⟩
  · intro hn i r
    change star (w * ((B i).product r).value h f) = 0
    rw [ChamberProduct.invisible _ _ _ (hzero ((hs h).1 hn) i r), mul_zero, star_zero]
  · change LatticeExpansion v (fun k x => ∫ q, κ k x q * K q ∂m.ν)
      (∑ i, ∫ r, star (w * ((B i).product r).value h f) ∂(B i).dm)
    have hJ : (fun k x => ∫ q, κ k x q * K q ∂m.ν) =
        fun k x => star (w * ∫ q, cut k x q * H q ∂m.ν.map e) :=
      funext fun k => funext fun x => (htr k x).2
    rw [hJ]
    have hc : (∑ i, ∫ r, star (w * ((B i).product r).value h f) ∂(B i).dm) =
        star (w * ∑ i, ∫ r, ((B i).product r).value h f ∂(B i).dm) := by
      rw [Finset.mul_sum, star_sum]
      exact Finset.sum_congr rfl fun i _ => scale_integral (B i).dm w _
    rw [hc]
    exact scale_expansion w hasym

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
