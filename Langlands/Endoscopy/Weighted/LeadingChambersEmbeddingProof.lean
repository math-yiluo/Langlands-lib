import Langlands.Endoscopy.Weighted.LeadingChambersEmbedding
import Langlands.Endoscopy.Weighted.FacetSplitApartmentProof
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.RegularParameterProof
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.ParabolicCocharacterConjugacy
import Langlands.GroupScheme.Rational.SmoothMaximalSplitTorusConjugacyProof

/-! # Moving the leading apartment by a single Levi Weyl element -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open GeometricLie Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace LeviEmbedding

variable {D : BasedDatum.{i,x,y}} {S R T : Set D.I}

section Pinning
variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} (L : LeviCoordinates p D S)

/-- Conjugate cocharacters of the pinned torus are related on pairings by a
Weyl element. Correct the conjugator inside the centralizer of the image. -/
theorem weyl_pairing {ν ξ : cocharacterLattice p.torus}
    (h : HomConjugate (CommGroupScheme.groupHom ν ≫ p.inclusion)
      (CommGroupScheme.groupHom ξ ≫ p.inclusion)) :
    ∃ a ∈ leviWeyl D S, ∀ χ, latticePairing _ (L.weight (a χ)) ξ =
      latticePairing _ (L.weight χ) ν := by
  obtain ⟨g, hg⟩ := h
  have hm := p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus
  obtain ⟨z, φ, hz, hc⟩ := exists_centralizing_conj_of_isMaximalSplitTorus
    (A := GroupScheme.Gm (Spec (CommRingCat.of K))) p.isConnectedReductive isSplitTorus_gm
    (CommGroupScheme.groupHom ξ ≫ p.inclusion) (hm.comp_iso (G.innerIso g)) hm ν ξ
      ((Category.assoc _ _ _).symm.trans hg) rfl
  have hn : IsNormalizingPoint p.inclusion (z * g) φ := by
    unfold IsNormalizingPoint
    rw [innerIso_mul_hom, ← Category.assoc, hz]
  have he : ν ≫ φ.hom = ξ := by
    have := hm.isSplitSubtorus.mono
    apply Chart.groupHom_cancel p.inclusion
    change (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom φ.hom) ≫ _ = _
    rw [Category.assoc, ← hz, ← Category.assoc, ← Category.assoc, hg, hc]
  obtain ⟨w, hw, hwχ⟩ := StarActionIndependence.exists_weyl_of_isNormalizingPoint p hn
  have hmem : RootPairing.Equiv.weightHom p.rootDatum w ∈ (leviWeyl D S).map L.conjugate := by
    rw [L.weyl_image]
    exact ⟨⟨w, hw⟩, rfl⟩
  obtain ⟨a, ha, haw⟩ := Subgroup.mem_map.1 hmem
  refine ⟨a, ha, fun χ => ?_⟩
  have hh : L.weight (a χ) = φ.inv ≫ L.weight χ := by
    rw [← L.conjugate_apply, haw, ← hwχ]
    rfl
  rw [hh, latticePairing_apply, latticePairing_apply, ← he, Category.assoc, Iso.hom_inv_id_assoc]

include L in
/-- The Weyl group in the character coordinates permutes the marked roots. -/
theorem permutes_roots {a : D.X ≃ₗ[ℤ] D.X} (ha : a ∈ leviWeyl D S)
    (j : D.I) (hj : j ∈ S) : ∃ j' ∈ S, a (D.datum.root j) = D.datum.root j' := by
  have hmem : L.conjugate a ∈ (leviWeyl D S).map L.conjugate := Subgroup.mem_map.mpr ⟨a, ha, rfl⟩
  rw [L.weyl_image] at hmem
  obtain ⟨w, hw⟩ := hmem
  obtain ⟨l, hl⟩ := L.index.surjective ⟨j, hj⟩
  refine ⟨L.index (w.val.indexEquiv l), (L.index (w.val.indexEquiv l)).property, ?_⟩
  apply L.weight.injective
  rw [← L.conjugate_apply, ← hw, ← show (L.index l).val = j from congrArg Subtype.val hl,
    L.root, L.root]
  exact w.val.toHom.root_weightMap_apply _ _ l

end Pinning

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))

local instance {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffineHom ((BC).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- Removing the chart conjugator puts the base-changed cocharacter on the
torus of the pinning. -/
theorem conjugate_pinned {C : Chart S P} {ψ : (GmF).toGrp ⟶ C.G}
    {w : D.X →ₗ[ℤ] ℤ} (hψ : C.InApartment ψ w) :
    HomConjugate (CommGroupScheme.groupHom hψ.torusCocharacter ≫ C.p.toSplitPinning.inclusion)
      (Dynamic.baseChangeCocharacter (algebraBaseMap F K) ψ) := by
  refine ⟨sectionOver K C.g, ?_⟩
  exact (Category.assoc _ _ _).trans hψ.baseChangeCocharacter_eq.symm

/-- Move a single invariant integral pairing from the changed chart to the
original chart using rational conjugation in the Levi. -/
theorem move_pairing {C : Chart S P} {q q' : Transport S k}
    (g : Points K C.G) (ht : C.Realizes q) (hs : (C.rechart g).Realizes q')
    (hm : C.MaxApartment) (w : D.X →ₗ[ℤ] ℤ) (hw : ∀ τ χ, w (q'.weight τ χ) = w χ) :
    ∃ a ∈ leviWeyl D S, ∀ τ χ, w (a.symm (q.weight τ χ)) = w (a.symm χ) := by
  obtain ⟨ψ, hψ⟩ := hs.exists_inApartment w hw
  obtain ⟨U, hU, j, hj, hpt⟩ := hm
  have := C.redG.connectedSpace
  obtain ⟨n, ξ, hn⟩ := exists_innerIso_comp_eq_cocharacter smoothMaximalSplitTorusConjugacy hj ψ
  have hconj : HomConjugate ψ (CommGroupScheme.groupHom ξ ≫ j) := ⟨n, hn⟩
  have hbase : HomConjugate (Dynamic.baseChangeCocharacter (algebraBaseMap F K) ψ)
      (Dynamic.baseChangeCocharacter (algebraBaseMap F K) (CommGroupScheme.groupHom ξ ≫ j)) :=
    (hconj.baseChange (algebraBaseMap F K)).precomp (Gm.baseChangeIso _).inv
  have hξ := C.inApartment_restrict hj hpt ξ
  obtain ⟨a, ha, hpair⟩ := weyl_pairing C.L
    (((conjugate_pinned hψ).trans hbase).trans (conjugate_pinned hξ).symm)
  let l := ((latticePairing U).flip ξ).comp (C.restrict hj hpt)
  have he (χ : D.X) : w (a.symm χ) = l χ := by
    have h := hpair (a.symm χ)
    rw [LinearEquiv.apply_symm_apply] at h
    exact ((hψ.latticePairing_torusCocharacter _).symm.trans h.symm).trans
      (hξ.latticePairing_torusCocharacter _)
  refine ⟨a, ha, fun τ χ => ?_⟩
  rw [he, he]
  exact Chart.InApartment.weight_transport ht hξ τ χ

/-- If a finite family covers a set closed under `x + n • y` and each member
containing two distinct parameters contains both `x` and `y`, one member covers
the whole set. -/
private theorem uniform {X J : Type*} [AddCommGroup X] [Finite J]
    (P : X → Prop) (Q : J → X → Prop) (hz : P 0)
    (hadd : ∀ x y, P x → P y → ∀ n : ℤ, P (x + n • y))
    (hline : ∀ i x y, ∀ m n : ℤ, m ≠ n → Q i (x + m • y) → Q i (x + n • y) →
      Q i x ∧ Q i y)
    (h : ∀ x, P x → ∃ i, Q i x) : ∃ i, ∀ x, P x → Q i x := by
  classical
  let := Fintype.ofFinite J
  suffices ∀ s : Finset J, (∀ x, P x → ∃ i ∈ s, Q i x) → ∃ i, ∀ x, P x → Q i x by
    apply this Finset.univ
    simpa using h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro hc
    obtain ⟨i, hi, -⟩ := hc 0 hz
    exact (Finset.notMem_empty i hi).elim
  | @insert i s _ ih =>
    intro hc
    by_cases hi : ∀ y, P y → Q i y
    · exact ⟨i, hi⟩
    push Not at hi
    obtain ⟨y, hy, hiy⟩ := hi
    apply ih
    intro x hx
    choose f hf hq using fun n : ℤ => hc _ (hadd x y hx hy n)
    obtain ⟨m, n, hmn, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hm := hq m
    rw [heq] at hm
    obtain ⟨h₁, h₂⟩ := hline (f n) x y m n hmn hm (hq n)
    refine ⟨f n, ?_, h₁⟩
    exact (Finset.mem_insert.mp (hf n)).resolve_left fun he => hiy (he ▸ h₂)

private theorem eq_of_two {a b c d m n : ℤ} (hmn : m ≠ n)
    (hm : a + m * b = c + m * d) (hn : a + n * b = c + n * d) :
    a = c ∧ b = d := by
  have he : (m - n) * (b - d) = 0 := by linear_combination hm - hn
  have hbd := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hmn))
  rw [hbd] at hm
  exact ⟨add_right_cancel hm, hbd⟩

/-- A single element of the finite Levi Weyl group works on all invariant
integral pairings of the changed chart. -/
theorem move_all {C : Chart S P} {q q' : Transport S k}
    (g : Points K C.G) (ht : C.Realizes q) (hs : (C.rechart g).Realizes q')
    (hm : C.MaxApartment) :
    ∃ a ∈ leviWeyl D S, ∀ w : D.X →ₗ[ℤ] ℤ, (∀ τ χ, w (q'.weight τ χ) = w χ) →
      ∀ τ χ, w (a.symm (q.weight τ χ)) = w (a.symm χ) := by
  let fixed := fun w : D.X →ₗ[ℤ] ℤ => ∀ τ χ, w (q'.weight τ χ) = w χ
  let good := fun (a : leviWeyl D S) (w : D.X →ₗ[ℤ] ℤ) =>
    ∀ τ χ, w (a.val.symm (q.weight τ χ)) = w (a.val.symm χ)
  have hline : ∀ i x y, ∀ m n : ℤ, m ≠ n → good i (x + m • y) → good i (x + n • y) →
      good i x ∧ good i y := by
    intro i x y m n hmn hm' hn'
    have h (τ : TameOperator k) (χ : D.X) :=
      eq_of_two (a := x (i.val.symm (q.weight τ χ))) (b := y (i.val.symm (q.weight τ χ)))
        (c := x (i.val.symm χ)) (d := y (i.val.symm χ)) hmn
        (by simpa using hm' τ χ) (by simpa using hn' τ χ)
    exact ⟨fun τ χ => (h τ χ).1, fun τ χ => (h τ χ).2⟩
  obtain ⟨a, ha⟩ := uniform fixed good (fun _ _ => rfl)
    (fun x y hx hy n τ χ => by simp [hx τ χ, hy τ χ]) hline (fun w hw => by
      obtain ⟨a, ha, ham⟩ := move_pairing g ht hs hm w hw
      exact ⟨⟨a, ha⟩, ham⟩)
  exact ⟨a.val, a.property, ha⟩

/-- Integral invariant pairings span the real fixed space. -/
theorem move_real {E : Chart T P} {t : Transport R k} {u : Transport T k}
    (hu : E.Realizes u) {a : D.X ≃ₗ[ℤ] D.X}
    (ha : ∀ w : D.X →ₗ[ℤ] ℤ, (∀ τ χ, w (u.weight τ χ) = w χ) →
      ∀ τ χ, w (a.symm (t.weight τ χ)) = w (a.symm χ))
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters D) (v : V) (hv : v ∈ u.flat e ∅) :
    e.symm (LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _) (e v)) ∈ t.flat e ∅ := by
  obtain ⟨H, hH, hfin⟩ := weightImageStatement hu
  have hmem := mem_span_realDirection_of_invariant H (z := e v) (fun g hg χ => by
    rw [← SetLike.mem_coe, hH] at hg
    obtain ⟨τ, rfl⟩ := hg
    simpa [ratMap] using hv.2 τ (ratMap D.X χ))
  let f := (LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _)).trans e.symm
  have hsub : Submodule.span ℝ
      (realDirection '' {w : D.X →ₗ[ℤ] ℤ | ∀ g ∈ H, ∀ χ, w (g χ) = w χ}) ≤
      (t.flat e ∅).comap f.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    have h := ha w (fun τ χ => hw _ (by
      rw [← SetLike.mem_coe, hH]
      exact ⟨τ, rfl⟩) χ)
    let l := w.comp a.symm.toLinearMap
    have he : LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _) (realDirection w) =
        realDirection l := by
      apply realCocharacters_ext
      intro χ
      change realDirection w ((a.baseChange ℤ ℚ _ _).symm (ratMap D.X χ)) = _
      have heq : (a.baseChange ℤ ℚ _ _).symm (ratMap D.X χ) = ratMap D.X (a.symm χ) := by
        apply (a.baseChange ℤ ℚ _ _).injective
        simp [ratMap]
      rw [heq, realDirection_ratMap, realDirection_ratMap]
      rfl
    change e.symm (LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _) (realDirection w)) ∈
      t.flat e ∅
    rw [he]
    refine ⟨?_, fun τ z => ?_⟩
    · rintro _ ⟨j, hj, rfl⟩
      simp at hj
    · rw [LinearEquiv.apply_symm_apply]
      exact realDirection_baseChange l _ (h τ) z
  exact hsub hmem

end LeviEmbedding

/-- The common Levi marking moves the centralizer apartment into the ambient
apartment by one element of the Weyl group of the Levi. -/
theorem leviWeylEmbedding : LeviWeylEmbeddingStatement.{i,x,y,r,u,v} := by
  intro D I R S k _ _ F _ _ _ _ A B P V _ _ _ e W t v₀ d N _ _ _ _ Y Z h o u w₀ H s g
    _ _ hr _ hal
  obtain ⟨q, hq, ht⟩ := subsystemTransportStatement Y.realizes Y.levi
  obtain ⟨q', hq', hs⟩ := subsystemTransportStatement hal.realizes (Y.levi.rechart g)
  obtain ⟨a, ha, ha'⟩ := LeviEmbedding.move_all g ht hs hal.levi_apartment
  refine ⟨a, ha, LeviEmbedding.move_real (a := a) (t := t) H.H.realizes ?_ e, fun j hj =>
    LeviEmbedding.permutes_roots Y.C.L (leviWeyl_mono Y.sub ha) j (h.1 hj)⟩
  intro w hw τ χ
  rw [← hq.weight τ]
  refine ha' w ?_ τ χ
  intro σ z
  rw [hq'.weight σ, ← hr.weight σ]
  exact hw σ z

end Langlands.Endoscopy.Weighted.Facet
