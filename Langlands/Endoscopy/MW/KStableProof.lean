import Langlands.Endoscopy.MW.KStable
import Langlands.Endoscopy.MW.KSpaceProof
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Stable classes from the corrected Galois differences -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW

section Action
variable {G H : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {δ : H ≅ H}
  {T V : RealTest}

private theorem act_one (θ : G ≅ G) (x : T ⟶ G.X) : twistedAction θ 1 x = x := by
  rw [twistedAction, MonObj.one_comp, one_mul, inv_one, mul_one]

private theorem act_mul (θ : G ≅ G) (a b x : T ⟶ G.X) :
    twistedAction θ (a * b) x = twistedAction θ a (twistedAction θ b x) := by
  unfold twistedAction
  rw [MonObj.mul_comp, mul_inv_rev]
  simp only [mul_assoc]

private theorem act_pull (θ : G ≅ G) (a : V ⟶ T) (y x : T ⟶ G.X) :
    a ≫ twistedAction θ y x = twistedAction θ (a ≫ y) (a ≫ x) := by
  simp only [twistedAction, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]

private theorem act_inv {x y : T ⟶ G.X} (h : twistedAction θ y x = x) :
    twistedAction θ y⁻¹ x = x := by
  calc
    _ = twistedAction θ y⁻¹ (twistedAction θ y x) := by rw [h]
    _ = _ := by rw [← act_mul, inv_mul_cancel, act_one]

private theorem fix_of_mem {x g : GeometricPoints G} (hg : g ∈ stableCentralizer θ x) :
    twistedAction θ g x = x := by
  unfold stableCentralizer at hg
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    rcases h with ⟨T, a, s, t, f, -, -, ht, -, hf, he⟩ | ⟨hc, hθ⟩
    · have e := congrArg (fun z => t ≫ z) he
      rwa [act_pull, hf, ← Category.assoc, ht, Category.id_comp] at e
    · rw [twistedAction, hθ, ← Subgroup.mem_center_iff.mp hc x, mul_inv_cancel_right]
  | one => exact act_one _ _
  | mul _ _ _ _ ha hb => rw [act_mul, hb, ha]
  | inv _ _ ha => exact act_inv ha

private theorem map_centralizer {x : GeometricPoints G} {z : GeometricPoints H}
    (e : GeometricPoints G ≃* GeometricPoints H)
    (hn : ∀ g, InNeutral θ x g → InNeutral δ z (e g))
    (hf : ∀ g, twistedAction θ g x = x → twistedAction δ (e g) z = z)
    {g : GeometricPoints G} (hg : g ∈ stableCentralizer θ x) :
    e g ∈ stableCentralizer δ z := by
  suffices stableCentralizer θ x ≤ (stableCentralizer δ z).comap e.toMonoidHom from this hg
  rw [stableCentralizer, Subgroup.closure_le]
  intro y hy
  change e y ∈ stableCentralizer δ z
  have hfix := hf y (fix_of_mem (Subgroup.subset_closure hy : y ∈ stableCentralizer θ x))
  apply Subgroup.subset_closure
  rcases hy with h | ⟨hc, -⟩
  · exact Or.inl (hn y h)
  · have hc' : e y ∈ Subgroup.center (GeometricPoints H) := by
      apply Subgroup.mem_center_iff.mpr
      intro w
      obtain ⟨b, rfl⟩ := e.surjective w
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hc b]
    refine Or.inr ⟨hc', ?_⟩
    rw [twistedAction, ← Subgroup.mem_center_iff.mp hc' z, mul_assoc] at hfix
    exact (mul_inv_eq_one.mp (mul_left_cancel (hfix.trans (mul_one z).symm))).symm

private theorem conj_centralizer (b : GeometricPoints G) {x g : GeometricPoints G}
    (hg : g ∈ stableCentralizer θ x) :
    b * g * b⁻¹ ∈ stableCentralizer θ (twistedAction θ b x) := by
  have hconj {T : RealTest} (b x y : T ⟶ G.X) (h : twistedAction θ y x = x) :
      twistedAction θ (b * y * b⁻¹) (twistedAction θ b x) = twistedAction θ b x := by
    rw [← act_mul, inv_mul_cancel_right, act_mul, h]
  refine map_centralizer (MulAut.conj b) ?_ (hconj b x) hg
  rintro y ⟨T, a, s, t, f, hc, hs, ht, h1, h2, hf⟩
  refine ⟨T, a, s, t, (a ≫ b) * f * (a ≫ b)⁻¹, hc, hs, ht, ?_, ?_, ?_⟩
  · rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, h1, mul_one, mul_inv_cancel]
  · rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, h2, ← Category.assoc, ht,
      Category.id_comp, MulAut.conj_apply]
  · rw [act_pull]
    exact hconj _ _ _ hf

private theorem gal_cancel (σ : Gamma) : galArrow σ ≫ galArrow σ⁻¹ = 𝟙 _ := by
  have he : galArrow (σ * σ⁻¹) = galArrow σ ≫ galArrow σ⁻¹ :=
    GaloisCocycle.arrow_mul ℝ (AlgebraicClosure ℝ) σ σ⁻¹
  rw [← he, mul_inv_cancel]
  exact GaloisCocycle.arrow_one ℝ (AlgebraicClosure ℝ)

private theorem gal_centralizer (σ : Gamma) {x g : GeometricPoints G}
    (hg : g ∈ stableCentralizer θ x) :
    galArrow σ ≫ g ∈ stableCentralizer θ (galArrow σ ≫ x) := by
  have hσ : galArrow σ⁻¹ ≫ galArrow σ = 𝟙 _ := by simpa using gal_cancel σ⁻¹
  let e : GeometricPoints G ≃* GeometricPoints G :=
    { toFun := fun x => galArrow σ ≫ x
      invFun := fun x => galArrow σ⁻¹ ≫ x
      left_inv := fun x => by dsimp only; rw [← Category.assoc, hσ, Category.id_comp]
      right_inv := fun x => by dsimp only; rw [← Category.assoc, gal_cancel, Category.id_comp]
      map_mul' := fun _ _ => MonObj.comp_mul _ _ _ }
  refine map_centralizer e ?_ ?_ hg
  · rintro y ⟨T, a, s, t, f, hc, hs, ht, h1, h2, hf⟩
    refine ⟨T, a ≫ galArrow σ⁻¹, galArrow σ ≫ s, galArrow σ ≫ t, f, hc, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp, gal_cancel]
    · rw [Category.assoc, ← Category.assoc t, ht, Category.id_comp, gal_cancel]
    · rw [Category.assoc, h1, MonObj.comp_one]
    · rw [Category.assoc, h2]; rfl
    · rw [Category.assoc, ← Category.assoc (galArrow σ⁻¹), hσ, Category.id_comp, hf]
  · intro y hy
    change twistedAction θ (galArrow σ ≫ y) _ = _
    rw [← act_pull, hy]

end Action

namespace KSpace
variable (K : KSpace) (i j k : K.family.Index)

private abbrev phi := (K.frame.ψ i j).toFun (𝟙 _)
private abbrev P := K.maps.transport i j (𝟙 _)
private abbrev u (σ : Gamma) := (K.family.component i).project (K.frame.u i j σ)
private abbrev pt (p : K.points) := (K.family.component p.1).G.constantPoint p.2 (barSpec ℝ)

private theorem transfer_comp (p : K.points) :
    K.transfer i p = K.P i j (K.transfer j p) :=
  K.maps.compatible.2.2.2 _ _ _ _ _

private theorem transfer_self (p : K.points) : K.transfer p.1 p = K.pt p := by
  apply (K.P p.1 p.1).injective
  exact (K.transfer_comp p.1 p.1 p).symm

private theorem u_comp (σ : Gamma) :
    K.u i k σ = K.phi i j (K.u j k σ) * K.u i j σ := by
  unfold u
  rw [K.frame.comp_u i j k, Component.project, MonObj.mul_comp]
  exact congrArg (· * _) (K.frame.lift i j (𝟙 _) (K.frame.u j k σ))

private theorem u_self (σ : Gamma) : K.u i i σ = 1 := by
  have h := K.u_comp i i i σ
  have he := mul_right_cancel (h.symm.trans (one_mul _).symm)
  exact (K.phi i i).injective (he.trans (map_one _).symm)

private theorem map_action {T : RealTest} (a : T ⟶ barSpec ℝ)
    (g x : T ⟶ (K.family.component j).G.X) :
    K.maps.transport i j a (twistedAction (K.θ j) g x) =
    twistedAction (K.θ i) ((K.frame.ψ i j).toFun a g) (K.maps.transport i j a x) := by
  have h := K.maps.compatible.2.1 i j a g x g⁻¹
  rw [GrpObj.inv_comp, map_inv, GrpObj.inv_comp] at h
  exact h

private theorem phi_centralizer {x g : K.Geo j} (hg : g ∈ stableCentralizer (K.θ j) x) :
    K.phi i j g ∈ stableCentralizer (K.θ i) (K.P i j x) := by
  refine map_centralizer (K.phi i j) ?_ ?_ hg
  · rintro y ⟨T, a, s, t, f, hc, hs, ht, h1, h2, hf⟩
    refine ⟨T, a, s, t, (K.frame.ψ i j).toFun a f, hc, hs, ht, ?_, ?_, ?_⟩
    · rw [← LocalGroupIso.naturality, h1, map_one]
    · rw [← LocalGroupIso.naturality, h2, ht]
    · have ha : K.maps.transport i j a (a ≫ x) = a ≫ K.P i j x := by
        simpa only [Category.comp_id] using K.maps.compatible.1 i j (𝟙 _) a x
      rw [← ha, ← map_action, hf]
  · intro y hy
    exact (K.map_action i j (𝟙 _) y x).symm.trans (congrArg (K.P i j) hy)

private theorem phi_descent (σ : Gamma) (y : K.Geo j) :
    K.phi i j (galArrow σ ≫ y) = K.u i j σ * (galArrow σ ≫ K.phi i j y) * (K.u i j σ)⁻¹ := by
  have h := K.frame.inner i j σ (𝟙 _) (galArrow σ ≫ y)
  rw [Category.id_comp, MulAut.conj_apply, Category.id_comp] at h
  have e := (K.frame.ψ i j).naturality (galArrow σ) (𝟙 _) y
  rw [Category.comp_id] at e
  rw [e] at h
  exact h

private theorem transfer_descent (σ : Gamma) (p : K.points) :
    K.transfer i p = twistedAction (K.θ i) (K.u i p.1 σ) (galArrow σ ≫ K.transfer i p) := by
  have h := K.maps.compatible.2.2.1 i p.1 σ (𝟙 _) (K.pt p)
  dsimp only at h
  rw [Category.id_comp, Category.id_comp] at h
  have hn := K.maps.compatible.1 i p.1 (𝟙 _) (galArrow σ) (K.pt p)
  rw [Category.comp_id, show galArrow σ ≫ K.pt p = K.pt p from
    (K.family.component p.1).G.constantPoint_naturality p.2 _] at hn
  rw [hn] at h
  exact h

private theorem diff_one (σ : Gamma) : K.difference i i 1 σ = 1 := by
  change (1 : K.Geo i) * (galArrow σ ≫ 1)⁻¹ * (K.u i i σ)⁻¹ = 1
  rw [MonObj.comp_one, K.u_self, inv_one, one_mul, one_mul]

private theorem diff_comp (σ : Gamma) (y : K.Geo j) (z : K.Geo i) :
    K.difference i k (K.phi i j y * z) σ =
      K.phi i j y * K.difference i j z σ * (K.phi i j y)⁻¹ * K.phi i j (K.difference j k y σ) := by
  change K.phi i j y * z * (galArrow σ ≫ (K.phi i j y * z))⁻¹ * (K.u i k σ)⁻¹ =
    K.phi i j y * (z * (galArrow σ ≫ z)⁻¹ * (K.u i j σ)⁻¹) * (K.phi i j y)⁻¹ *
      K.phi i j (y * (galArrow σ ≫ y)⁻¹ * (K.u j k σ)⁻¹)
  rw [MonObj.comp_mul, K.u_comp i j k, map_mul, map_mul, map_inv, map_inv, K.phi_descent]
  group

private theorem action_comp {p q : K.points} {y : K.Geo q.1}
    (hy : K.transfer q.1 p = twistedAction (K.θ q.1) y (K.pt q)) :
    K.transfer i p = twistedAction (K.θ i) (K.phi i q.1 y) (K.transfer i q) := by
  rw [K.transfer_comp i q.1 p, hy]
  exact K.map_action i q.1 (𝟙 _) y (K.pt q)

private theorem Y_comp {p q : K.points} {y : K.Geo q.1} {z : K.Geo i}
    (hy : K.transfer q.1 p = twistedAction (K.θ q.1) y (K.pt q))
    (hY : y ∈ K.Y p q.1) (hZ : z ∈ K.Y q i) : K.phi i q.1 y * z ∈ K.Y p i := by
  intro σ
  rw [K.diff_comp]
  apply Subgroup.mul_mem
  · rw [K.action_comp i hy]
    exact conj_centralizer _ (hZ σ)
  · rw [K.transfer_comp i q.1 p]
    exact K.phi_centralizer i q.1 (hY σ)

private theorem Y_reverse {p q : K.points} {y : K.Geo q.1}
    (hy : K.transfer q.1 p = twistedAction (K.θ q.1) y (K.pt q))
    (hY : y ∈ K.Y p q.1) : (K.phi p.1 q.1 y)⁻¹ ∈ K.Y q p.1 := by
  intro σ
  let b := K.phi p.1 q.1 y
  let d := K.difference p.1 q.1 b⁻¹ σ
  have he : b * d * b⁻¹ * K.phi p.1 q.1 (K.difference q.1 p.1 y σ) = 1 := by
    rw [show b * d * b⁻¹ * _ = _ from (K.diff_comp p.1 q.1 p.1 σ y b⁻¹).symm,
      show K.phi p.1 q.1 y * b⁻¹ = 1 from mul_inv_cancel b, K.diff_one]
  have hm : b * d * b⁻¹ ∈ stableCentralizer (K.θ p.1) (K.transfer p.1 p) := by
    rw [eq_inv_of_mul_eq_one_left he, K.transfer_comp p.1 q.1 p]
    exact Subgroup.inv_mem _ (K.phi_centralizer p.1 q.1 (hY σ))
  rw [K.action_comp p.1 hy] at hm
  have h := conj_centralizer b⁻¹ hm
  change b⁻¹ * (b * d * b⁻¹) * (b⁻¹)⁻¹ ∈ stableCentralizer (K.θ p.1)
    (twistedAction (K.θ p.1) b⁻¹ (twistedAction (K.θ p.1) b (K.transfer p.1 q))) at h
  rw [← act_mul, inv_mul_cancel, act_one, inv_inv, mul_assoc b d, inv_mul_cancel_left, inv_mul_cancel_right] at h
  exact h

private def rel (s : Prop) (p q : K.points) : Prop :=
  ∃ y : K.Geo q.1, (s → y ∈ K.Y p q.1) ∧ K.transfer q.1 p = twistedAction (K.θ q.1) y (K.pt q)

private theorem rel_equiv (s : Prop) : Equivalence (K.rel s) := by
  constructor
  · intro p
    refine ⟨1, fun _ σ => ?_, ?_⟩
    · rw [K.diff_one]; exact Subgroup.one_mem _
    · rw [act_one, K.transfer_self]
  · rintro p q ⟨y, hY, hy⟩
    refine ⟨(K.phi p.1 q.1 y)⁻¹, fun h => K.Y_reverse hy (hY h), ?_⟩
    have he := K.action_comp p.1 hy
    rw [K.transfer_self] at he
    rw [he, ← act_mul, inv_mul_cancel, act_one]
  · rintro p q r ⟨y, hY, hy⟩ ⟨z, hZ, hz⟩
    refine ⟨K.phi r.1 q.1 y * z, fun h => K.Y_comp r.1 hy (hY h) (hZ h), ?_⟩
    rw [act_mul, ← hz, ← K.action_comp r.1 hy]

private theorem stable_equiv : Equivalence K.Stable := by
  have h : K.Stable = K.rel True := by
    funext p q
    apply propext
    simp only [Stable, rel, true_implies]
  rw [h]
  exact K.rel_equiv True

private theorem conjugate_equiv : Equivalence K.Conjugate := by
  have h : K.Conjugate = Function.swap (K.rel False) := by
    funext p q
    apply propext
    simp only [Conjugate, Function.swap, rel, false_implies, true_and]
    rfl
  rw [h]
  have e := K.rel_equiv False
  exact ⟨e.refl, fun h => e.symm h, fun a b => e.trans b a⟩

private theorem stable_single (x z : (K.family.component i).points) :
    K.Stable ⟨i, x⟩ ⟨i, z⟩ ↔ StableInChart (K.θ i) x z := by
  have e : K.transfer i ⟨i, x⟩ = (K.family.component i).G.constantPoint x (barSpec ℝ) :=
    K.transfer_self ⟨i, x⟩
  simp only [Stable, Y, Set.mem_ofPred_eq, difference, e, StableInChart,
    show ∀ σ, (K.family.component i).project (K.frame.u i i σ) = 1 from K.u_self i, inv_one, mul_one]
  exact exists_congr (fun _ => and_comm)

private theorem rational_value (p : K.points) {y : K.Geo i} (hy : y ∈ K.Y p i) (σ : Gamma) :
    galArrow σ ≫ K.atConjugator p i y = K.atConjugator p i y := by
  have hfix := fix_of_mem (hy σ)
  have e := K.transfer_descent i σ p
  have h : twistedAction (K.θ i) (K.u i p.1 σ)⁻¹ (K.transfer i p) = galArrow σ ≫ K.transfer i p := by
    exact (congrArg (twistedAction (K.θ i) (K.u i p.1 σ)⁻¹) e).trans (by
      rw [← act_mul, inv_mul_cancel, act_one])
  rw [atConjugator, act_pull, GrpObj.comp_inv, ← h, ← act_mul]
  have hd : (galArrow σ ≫ y)⁻¹ * (K.u i p.1 σ)⁻¹ = y⁻¹ * K.difference i p.1 y σ := by
    unfold difference u
    group
  rw [hd, act_mul, hfix]

open GaloisPointComparison GaloisPoint

private theorem rational_of_fixed (A : Component ℝ) (g : GeometricPoints A.G)
    (h : ∀ σ : Gamma, galArrow σ ≫ g = g) :
    ∃! x : A.points, A.G.constantPoint x (barSpec ℝ) = g := by
  have : IsAffineHom A.G.X.hom := A.reductive.isAffineHom
  have : IsAffine A.G.X.left := isAffine_of_isAffineHom A.G.X.hom
  let : IsGalois ℝ (AlgebraicClosure ℝ) := IsAlgClosure.isGalois _ _
  let eqv := rationalCoeffEquiv ℝ A.G
  let m := extend ℝ (AlgebraicClosure ℝ) A.G
  have he (x : A.points) : m (eqv x) = A.G.constantPoint x (barSpec ℝ) := by
    apply Over.OverMorphism.ext
    change _ ≫ (rationalCoeffEquiv ℝ A.G x).left = (barSpec ℝ).hom ≫ x.left
    rw [rationalCoeffEquiv_left]
    rfl
  obtain ⟨z, hz⟩ := (mem_range_extend_iff_algebraic ℝ (AlgebraicClosure ℝ) A.G g).mpr h
  have hx : A.G.constantPoint (eqv.symm z) (barSpec ℝ) = g := by
    rw [← he, eqv.apply_symm_apply]; exact hz
  refine ⟨eqv.symm z, hx, fun x hx' => eqv.injective ?_⟩
  apply extend_injective ℝ (AlgebraicClosure ℝ) A.G
  change m (eqv x) = m (eqv (eqv.symm z))
  rw [he, he, hx, hx']

private theorem double_equiv (p : K.points) : Equivalence (K.SameDouble p i) := by
  constructor
  · intro y
    exact ⟨1, Subgroup.one_mem _, 1, by rw [constantPoint_one, one_mul, mul_one]⟩
  · rintro y _ ⟨l, hl, r, rfl⟩
    refine ⟨l⁻¹, Subgroup.inv_mem _ hl, r⁻¹, ?_⟩
    rw [constantPoint_inv]
    group
  · rintro y _ _ ⟨l, hl, r, rfl⟩ ⟨l', hl', r', rfl⟩
    refine ⟨l' * l, Subgroup.mul_mem _ hl' hl, r * r', ?_⟩
    rw [constantPoint_mul]
    group

private theorem double_value (p : K.points) (y z : K.Geo i) (hy : y ∈ K.Y p i)
    (hz : K.SameDouble p i y z) : z ∈ K.Y p i ∧
    ∃ r : (K.family.component i).points, K.atConjugator p i z =
      twistedAction (K.θ i) ((K.family.component i).G.constantPoint r _) (K.atConjugator p i y) := by
  obtain ⟨l, hl, r, rfl⟩ := hz
  constructor
  · intro σ
    have ht := conj_centralizer (K.u i p.1 σ) (gal_centralizer σ hl)
    rw [← K.transfer_descent i σ p] at ht
    have hd : K.difference i p.1 (l * y * (K.family.component i).G.constantPoint r _) σ =
        l * K.difference i p.1 y σ * (K.u i p.1 σ * (galArrow σ ≫ l) * (K.u i p.1 σ)⁻¹)⁻¹ := by
      unfold difference u
      rw [MonObj.comp_mul, MonObj.comp_mul, constantPoint_naturality]
      group
    rw [hd]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hl (hy σ)) (Subgroup.inv_mem _ ht)
  · refine ⟨r⁻¹, ?_⟩
    rw [atConjugator, atConjugator, mul_inv_rev, mul_inv_rev, act_mul, act_mul,
      act_inv (fix_of_mem hl), constantPoint_inv]

end KSpace

theorem kStable : KStableStatement := by
  intro K
  refine ⟨K.conjugate_equiv, K.stable_equiv, ?_, K.stable_single, ?_, ?_, ?_⟩
  · rintro p q hpq
    obtain ⟨y, _, hy⟩ := K.stable_equiv.symm hpq
    exact ⟨y, hy⟩
  · intro p i y hy
    exact KSpace.rational_of_fixed _ _ (K.rational_value i p hy)
  · exact fun p i => K.double_equiv i p
  · exact fun p i => K.double_value i p

end Langlands.Endoscopy.MW
