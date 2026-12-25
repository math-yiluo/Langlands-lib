import Langlands.Endoscopy.Weighted.HyperspecialMatching
import Langlands.Endoscopy.Weighted.HyperspecialTwistIndexProof
import Langlands.Endoscopy.Weighted.DescentStableClassProof
import Langlands.Endoscopy.Weighted.LieGeometricAdjoint
import Langlands.Endoscopy.Weighted.HyperspecialClassSupportProof
import Langlands.Endoscopy.Weighted.GeometricTwistCentralizerProof
import Langlands.Endoscopy.Weighted.SurvivingClassLabelsProof

/-! # Proof of the rational matching parametrization on the hyperspecial coset -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open TwistedConjugacy CharZeroLocalField
open scoped ValuativeRel GeometricLie CategoryTheory.MonObj

universe u v w t e l a b d

namespace HyperspecialMatching

section Groups

variable {G : Type*} {X : Type*} {Γ : Type*} {R : Type*} [Group G] [Group Γ]
  [MulDistribMulAction Γ G] [MulAction Γ X] [Group R]

/-- When the origin is rational, the coset of the rational points through it
consists of the rational points of the twisted space. -/
lemma mem_coset_iff (B : TwistedSpace G X) (j : R →* G) (hj : j.range = fixedGroup Γ G)
    (hl : ∀ (σ : Γ) g x, σ • B.left g x = B.left (σ • g) (σ • x)) {o : X}
    (ho : ∀ σ : Γ, σ • o = o) (x : X) :
    x ∈ twistedCoset B j.range o ↔ ∀ σ : Γ, σ • x = x := by
  constructor
  · rintro ⟨g, hg, rfl⟩ σ
    rw [hj] at hg
    rw [hl, ho, hg σ]
  · intro hx
    obtain ⟨g, rfl⟩ := (B.left_bijective o).2 x
    refine ⟨g, ?_, rfl⟩
    rw [hj]
    intro σ
    have h := hx σ
    rw [hl, ho] at h
    exact (B.left_bijective o).1 h

/-- Conjugating a centralizing element by `y` centralizes `y η y⁻¹`. -/
lemma conj_mem_centralizer (B : TwistedSpace G X) {x₀ : X} {c : G}
    (hc : c ∈ B.centralizer x₀) (y : G) :
    y * c * y⁻¹ ∈ B.centralizer (B.conj y⁻¹ x₀) := by
  change B.conj (y * c * y⁻¹) (B.conj y⁻¹ x₀) = B.conj y⁻¹ x₀
  rw [← B.conj_mul, show y⁻¹ * (y * c * y⁻¹) = c * y⁻¹ by group, B.conj_mul]
  rw [show B.conj c x₀ = x₀ from hc]

/-- Conjugation by `x⁻¹` undoes conjugation by `x`. -/
lemma conj_inv_conj (B : TwistedSpace G X) (x : G) (p : X) : B.conj x⁻¹ (B.conj x p) = p := by
  rw [← B.conj_mul, mul_inv_cancel, TwistedSpace.conj, inv_one, B.one_left, B.right_one]

/-- A centralizing element commutes with the point under the two translations. -/
lemma right_eq_left (B : TwistedSpace G X) {p : X} {c : G} (hc : c ∈ B.centralizer p) :
    B.right p c = B.left c p := by
  have h : B.right (B.left c⁻¹ p) c = p := hc
  calc B.right p c = B.right (B.left c (B.left c⁻¹ p)) c := by
        rw [← B.mul_left, mul_inv_cancel, B.one_left]
    _ = B.left c (B.right (B.left c⁻¹ p) c) := B.commute _ _ _
    _ = B.left c p := by rw [h]

/-- A chart that is injective on a stable set and transports conjugation
reflects and preserves conjugacy relations between members of that set. -/
lemma conj_iff_of_chart {G₀ : Type*} {R' : Type*} {X' : Type*} [Group R'] (B : TwistedSpace G X)
    (B' : TwistedSpace R' X') (C : Set X) (point : X → X') (hinj : Set.InjOn point C)
    (f : G₀ → G) (f' : G₀ → R')
    (hchart : ∀ x ∈ C, ∀ g, B.conj (f g) x ∈ C ∧ point (B.conj (f g) x) = B'.conj (f' g) (point x))
    {x x' : X} (hx : x ∈ C) (hx' : x' ∈ C) (g : G₀) :
    B.conj (f g) x = x' ↔ B'.conj (f' g) (point x) = point x' := by
  rw [← (hchart x hx g).2]
  constructor
  · intro h
    rw [h]
  · exact fun h => hinj (hchart x hx g).1 hx' h

/-- One vector in each orbit of `H y` meeting `W y`. The sets `W y` need not be
stable under `H y`. -/
lemma exists_reps {𝔤 : Type*} [MulAction G 𝔤] {Y : Type*} (H : Y → Subgroup G)
    (W : Y → Set 𝔤) :
    ∃ S : Y → Set 𝔤, (∀ y, S y ⊆ W y) ∧
      (∀ y, ∀ Z ∈ W y, ∃ Z' ∈ S y, ∃ n ∈ H y, n • Z' = Z) ∧
      (∀ y, ∀ Z ∈ S y, ∀ Z' ∈ S y, ∀ n ∈ H y, n • Z = Z' → Z = Z') := by
  let s : ∀ y, Setoid (W y) := fun y =>
    { r := fun a b => ∃ n ∈ H y, n • a.val = b.val
      iseqv := by
        refine ⟨fun a => ⟨1, (H y).one_mem, one_smul _ _⟩, ?_, ?_⟩
        · rintro a b ⟨n, hn, h⟩
          exact ⟨n⁻¹, (H y).inv_mem hn, by rw [← h, inv_smul_smul]⟩
        · rintro a b c ⟨n, hn, h⟩ ⟨m, hm, h'⟩
          exact ⟨m * n, (H y).mul_mem hm hn, by rw [mul_smul, h, h']⟩ }
  refine ⟨fun y => Set.range fun c : Quotient (s y) => (Quotient.out c).val, ?_, ?_, ?_⟩
  · rintro y _ ⟨c, rfl⟩
    exact (Quotient.out c).property
  · intro y Z hZ
    obtain ⟨n, hn, h⟩ := Quotient.mk_out (s := s y) ⟨Z, hZ⟩
    exact ⟨_, ⟨_, rfl⟩, n, hn, h⟩
  · rintro y _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ n hn h
    have hc : c = c' := by
      rw [← Quotient.out_eq c, ← Quotient.out_eq c']
      exact Quotient.sound ⟨n, hn, h⟩
    rw [hc]

end Groups

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {M : IntegralModel ↥𝒪[F] F G} {X : Type a}
  {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The rational points embed into the geometric points, with image the
Galois-fixed points. -/
lemma rational_map (hG : IsConnectedReductive G) :
    Function.Injective (twistRationalMap F G) ∧ (twistRationalMap F G).range =
      fixedGroup (SeparableClosure F ≃ₐ[F] SeparableClosure F)
        (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  refine ⟨(GaloisPoint.extend_injective F (SeparableClosure F) G).comp
    (rationalCoeffEquiv F G).injective, ?_⟩
  ext g
  refine Iff.trans ?_ (GaloisPoint.mem_range_extend_iff_algebraic F (SeparableClosure F) G g)
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rationalCoeffEquiv F G x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (rationalCoeffEquiv F G).surjective x
    exact ⟨y, rfl⟩

omit [CharZero F] in
/-- The fixed centre and the connected fixed group both stabilize the base point. -/
lemma isotropy_le (T : HyperspecialTwistData M B) : T.I ≤ B.centralizer T.base := by
  apply sup_le
  · intro z hz
    exact (B.mem_centralizer_iff_ad_eq T.base z).mpr hz.2
  · rintro _ ⟨x, rfl⟩
    apply (B.mem_centralizer_iff_ad_eq T.base _).mpr
    change (B.ad T.base).toMonoidHom _ = _
    rw [T.action, affinePointsTarget_apply, affinePointsTarget_apply,
      Category.assoc, ← Grp.comp_hom_hom, T.neutral.comp_eq]

/-- The connected subgroup has finite index in `I`. -/
lemma relIndex_ne_zero (hG : IsConnectedReductive G) (T : HyperspecialTwistData M B) :
    T.N.relIndex T.I ≠ 0 := by
  obtain ⟨hfin, -⟩ := twistCentralLifts F G hG T.α (residueChar F) T.m (residueChar_prime F)
    T.pos T.tame T.power T.D T.i T.neutral
  unfold HyperspecialTwistData.I
  rw [T.action]
  exact @Subgroup.index_ne_zero_of_finite _ _ _ hfin

omit [CharZero F] in
/-- The connected subgroup is normal in `I`, which it generates with central points. -/
lemma normal (T : HyperspecialTwistData M B) : (T.N.subgroupOf T.I).Normal :=
  Subgroup.normal_subgroupOf_sup_of_le_normalizer
    (inf_le_left.trans (Subgroup.center_le_normalizer _))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Central geometric points act trivially on the geometric Lie algebra. -/
lemma center_smul (hG : IsConnectedReductive G) [IsAffineHom G.X.hom]
    {c : G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    (hc : c ∈ Subgroup.center (G.affinePoints (CommAlgCat.of F (SeparableClosure F))))
    (Z : Additive (lieKernel G (SeparableClosure F))) : c • Z = Z := by
  have : IsAlgClosed (SeparableClosure F) :=
    IsSepClosed.isAlgClosed_of_perfectField (SeparableClosure F)
  exact GeometricLie.center_smul (SeparableClosure F) G
    (hG.baseChange_fieldPoint (algebraBaseMap F (SeparableClosure F))) hc Z

end HyperspecialMatching

open HyperspecialMatching

set_option maxHeartbeats 2000000 in
theorem hyperspecialMatching_of
    (h₁ : HyperspecialClassSupportStatement.{u,v,w,t,e,l,a,b})
    (h₂ : GeometricTwistCentralizerStatement.{t,a,t,t})
    (h₃ : SurvivingClassLabelsStatement.{u,v,w,t,e,l,t,t,a,d,max d t}) :
    HyperspecialMatchingStatement.{u,v,w,t,e,l,a,b,d} := by
  intro F _ _ _ _ _ P r G hG M hM hbound Γ A j 𝔤 X _ B T L Y t exp V Z₀ hl hr horig ht hV
    hexp hexpΓ hinj hZ₀ hZ₀N hZ₀Γ δ₀ hreg hroots hlocus hconn H _ _ _ _ i k hpos hord hunip
    survives h I N
  have : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨hjinj, hj⟩ := rational_map hG
  change j.range = fixedGroup Γ (G.affinePoints A) at hj
  have hcoset := fun x => mem_coset_iff B j hj hl horig x
  have hbase : ∀ σ : Γ, σ • T.base = T.base := (hcoset T.base).1 T.rational
  have hIη := isotropy_le T
  have hNI : T.N ≤ T.I := le_sup_right
  have hnormal := normal T
  have hcent : ∀ c ∈ twistCenter (B.ad T.base).toMonoidHom, ∀ Z : 𝔤, c • Z = Z :=
    fun c hc Z => center_smul hG hc.1 Z
  have hDSC := fun S (hS : RepresentsTwistedLieClasses Γ j T.N Z₀ t S) =>
    descentStableClassStatement_holds.{t,a,t,t,d,t} B j ⊤ T.I T.N
      (twistCenter (B.ad T.base).toMonoidHom) T.base t exp V Z₀ S hj hl hr hbase
      (fun _ _ _ => Subgroup.mem_top _) hNI le_top hnormal hIη le_rfl hcent ht
      (fun σ g Z => smul_distrib_smul σ g Z) hV hexp hexpΓ hinj hZ₀ hZ₀Γ
      (inf_le_left.trans hreg) hS.1 hS.2.1 hS.2.2
  have hidxNI := relIndex_ne_zero hG T
  obtain ⟨-, -, hC3, hC4⟩ := h₁ P G hG M hM hbound L
  obtain ⟨-, hJordan⟩ := hC4 i k hpos
  have hconjL : ∀ x ∈ twistedCoset B j.range T.origin, ∀ x' ∈ twistedCoset B j.range T.origin,
      ∀ g : rationalPoints G,
        B.conj (j g) x = x' ↔ P.R.space.conj (L.f g) (L.point x) = L.point x' :=
    fun x hx x' hx' g => conj_iff_of_chart B P.R.space _ L.point L.faithful j L.f hC3 hx hx' g
  -- Support: a member whose ambient conjugate meets the unit has a surviving twist.
  have hsupp : ∀ y ∈ twistLocus Γ ⊤ T.I, ∀ Z ∈ transportedClass Γ (lieOrbit T.N Z₀) y,
      ∀ g : P.R.G, P.R.space.conj g (L.point (descentPoint B exp T.base y Z)) ∈ P.R.coset →
        twistSurvives Γ B ⊤ T.base T.unit y := by
    intro y hy Z hZ g hg
    obtain ⟨n, hn, hnZ⟩ := hZ.2
    have hZV : Z ∈ V := by
      have h1 : y • (y⁻¹ • Z) = Z := smul_inv_smul y Z
      rw [← h1, ← hnZ]
      exact hV _ _ (hV _ _ hZ₀)
    have hexpZ : exp Z ∈ fixedGroup Γ (G.affinePoints A) := fun σ => by
      rw [hexpΓ σ Z hZV, hZ.1 σ]
    rw [← hj] at hexpZ
    obtain ⟨u, hu⟩ := hexpZ
    have hξ := (transportedTwist F G hG M hM hbound T y hy).1
    have hcen : exp Z ∈ B.centralizer (B.conj y⁻¹ T.base) := by
      have h1 : exp Z = y * (n * exp Z₀ * n⁻¹) * y⁻¹ := by
        rw [← hexp n Z₀ hZ₀, ← hexp y (n • Z₀) (hV n Z₀ hZ₀), hnZ, smul_inv_smul]
      rw [h1]
      exact conj_mem_centralizer B
        (hIη (hNI (T.N.mul_mem (T.N.mul_mem hn hZ₀N) (T.N.inv_mem hn)))) y
    refine hJordan y hy _ (L.f u) ⟨?_, ?_, hord y hy, hunip u ⟨Z, hZV, hu.symm⟩⟩ ⟨g, hg⟩
    · change L.point (B.left (exp Z) (B.conj y⁻¹ T.base)) = _
      rw [← hu]
      exact L.left u _ hξ
    · rw [← L.right u _ hξ, ← L.left u _ hξ, hu, right_eq_left B hcen]
  have hSex : ∃ S, RepresentsTwistedLieClasses Γ j T.N Z₀ t S :=
    exists_reps (fun y => rationalConjugate j T.N (t y))
      (fun y => transportedClass Γ (lieOrbit T.N Z₀) (t y))
  have htop : ((⊤ : Subgroup (G.affinePoints A)).comap j).map j = j.range := by
    rw [Subgroup.comap_top, MonoidHom.range_eq_map]
  have hlocC : ∀ δ ∈ rationalGeometricClass B Γ ⊤ δ₀, δ ∈ twistedCoset B j.range T.origin :=
    fun δ hδ => (hcoset δ).2 hδ.1
  have hfM : ∀ g : rationalPoints G, L.f g ∈ P.M := fun g => by
    rw [← L.image]
    exact ⟨g, rfl⟩
  have hcover : ∀ S, RepresentsTwistedLieClasses Γ j T.N Z₀ t S → ∀ δ ∈ P.locus r,
      ∃ q : {q : Y × 𝔤 // q.2 ∈ S q.1}, P.R.space.IsConjugate P.M δ
        (L.point (descentPoint B exp T.base (t q.1.1) q.1.2)) := by
    intro S hS δ hδ
    obtain ⟨-, -, -, hmem, hconj⟩ := hDSC S hS
    rw [hlocus] at hδ
    obtain ⟨δ', hδ', rfl⟩ := hδ
    obtain ⟨q, x, hx, hxq⟩ := hconj δ' hδ'
    rw [htop] at hx
    obtain ⟨g, rfl⟩ := hx
    exact ⟨q, L.f g, hfM g, (hconjL _ (hlocC _ hδ') _ (hlocC _ (hmem q)) g).1 hxq⟩
  have hindex := hyperspecialTwistIndex F G hG M hM hbound T t ht
  refine ⟨hindex.1, ?_, ?_, hSex, ?_⟩
  · intro hunit
    have h1 : (1 : G.affinePoints A) ∈ twistLocus Γ ⊤ T.I :=
      ⟨Subgroup.mem_top _, fun σ => by rw [smul_one, inv_one, one_mul]; exact T.I.one_mem⟩
    obtain ⟨y, g, hg, a, ha, h1'⟩ := ht.covers 1 h1
    refine ⟨⟨y, g, hg, ?_⟩⟩
    have hga : g * t y = a⁻¹ := eq_inv_of_mul_eq_one_left h1'.symm
    rw [hga, inv_inv, show B.conj a T.base = T.base from hIη ha]
    exact hunit
  · intro hE δ hδ g hg
    obtain ⟨S, hS⟩ := hSex
    obtain ⟨q, x, -, hxq⟩ := hcover S hS δ hδ
    refine hE.false ⟨q.1.1, hsupp (t q.1.1) (ht.mem _) q.1.2 (hS.1 _ q.2) (x⁻¹ * g) ?_⟩
    rw [← hxq, P.R.space.conj_mul, conj_inv_conj]
    exact hg
  · intro S hS Ξ ϕ ψ
    obtain ⟨-, hfam, -, hmem, -⟩ := hDSC S hS
    rw [htop] at hfam
    have hϕC : ∀ q, ϕ q ∈ twistedCoset B j.range T.origin := fun q => hlocC _ (hmem q)
    have hψloc : ∀ q, ψ q ∈ P.locus r := fun q => by
      rw [hlocus]
      exact ⟨ϕ q, hmem q, rfl⟩
    have hsurv : ∀ (q : Ξ) (g : P.R.G), P.R.space.conj g (ψ q) ∈ P.R.coset → survives q.1.1 :=
      fun q g hg => hsupp (t q.1.1) (ht.mem _) q.1.2 (hS.1 _ q.2) g hg
    have hiff : ∀ p q g, B.conj (j g) (ϕ p) = ϕ q ↔ P.R.space.conj (L.f g) (ψ p) = ψ q :=
      fun p q g => hconjL _ (hϕC p) _ (hϕC q) g
    refine ⟨hfam, hψloc, hcover S hS, hsurv, fun hne => ?_⟩
    refine h₃ P r B j L.f (fun q : Ξ => q.1.1) ϕ ψ I N survives hjinj L.injective L.image hfam
      hiff hψloc (hcover S hS) hsurv ?_ hne hindex.1 hindex.2.2
    intro p _ k g hg hgk
    obtain ⟨δ, hδC, Cg, hpt, htorus, hconnk⟩ := hconn k
    rw [← L.image] at hg
    obtain ⟨g', rfl⟩ := hg
    have hδp : B.conj (j g') δ = ϕ p := by
      rw [hconjL _ hδC _ (hϕC p), hpt]
      exact hgk
    obtain ⟨-, -, huniq⟩ := h₂ (Γ := Γ) B T.base T.I T.N exp V Z₀ (hNI.trans hIη) hNI hidxNI
      hV hexp hinj hZ₀ hreg hroots (t p.1.1) p.1.2 (hS.1 _ p.2)
    have hCg := huniq δ (j g') hδp Cg htorus
    rw [hconnk]
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      have hb : j (g'⁻¹ * a * g') ∈ B.centralizer (ϕ p) ⊓
          T.N.map (MulAut.conj (t p.1.1)).toMonoidHom := by
        rw [← hCg]
        refine ⟨j a, ha, ?_⟩
        simp only [map_mul, map_inv, MulEquiv.coe_toMonoidHom, MulAut.conj_inv_apply]
      have hfb : (MulAut.conj (L.f g')⁻¹).toMonoidHom (L.f a) = L.f (g'⁻¹ * a * g') := by
        simp only [map_mul, map_inv, MulEquiv.coe_toMonoidHom, MulAut.conj_inv_apply]
      rw [hfb]
      exact ⟨(hiff p p _).1 hb.1, _, hb.2, rfl⟩
    · rintro ⟨hxc, b, hb, rfl⟩
      have hjb : j b ∈ B.centralizer (ϕ p) := (hiff p p b).2 hxc
      have hmemC : j b ∈ Cg.map (MulAut.conj (j g')⁻¹).toMonoidHom := by
        rw [hCg]
        exact ⟨hjb, hb⟩
      obtain ⟨c, hc, hcb⟩ := hmemC
      have hc' : c = j (g' * b * g'⁻¹) := by
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hcb
        simp only [map_mul, map_inv, ← hcb]
        group
      refine ⟨L.f (g' * b * g'⁻¹), ⟨_, by rw [SetLike.mem_coe, Subgroup.mem_comap, ← hc']; exact hc, rfl⟩, ?_⟩
      simp only [map_mul, map_inv, MulEquiv.coe_toMonoidHom, MulAut.conj_inv_apply]
      group

/-- Rational matching parametrization and multiplicities on the hyperspecial coset. -/
theorem hyperspecialMatching : HyperspecialMatchingStatement.{u,v,w,t,e,l,a,b,d} :=
  hyperspecialMatching_of hyperspecialClassSupport geometricTwistCentralizerStatement_holds
    survivingClassLabels

end Langlands.Endoscopy.Weighted.Unramified
