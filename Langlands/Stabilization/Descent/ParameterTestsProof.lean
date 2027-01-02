import Langlands.Stabilization.Descent.ParameterTests
import Langlands.Stabilization.Descent.ChamberFibreProof
import Langlands.Stabilization.Descent.ExceptionalParametersProof
import Langlands.Stabilization.Descent.LevelComparisonProof

/-! # Reading the tests of MW VII.1 in ordinary prenorm coordinates -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme Global TwistedElliptic StableParameters GeometricCoefficients
open GeometricCoefficients.Input.Parameters GeometricCoefficients.CentreTest

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L} {M : Model A D}

private theorem omega_eq_value (C : Comparison M) (p : MW.Raw A D) (σ : Gal F) :
    (C.pair p).omega σ = value p σ :=
  Subtype.ext (C.omega p σ)

/-- Present the point with unit origin so that the norm is evaluated at the point itself. -/
private theorem fixedCentre_eq (h : ParameterEllipticityStatement) (C : Comparison M)
    (Y : Cocharacters M.coords) (p : MW.Raw A D) :
    Y.fixedCentre (C.pair p) = FixedCentre M Y p := by
  obtain ⟨t, ht⟩ := A.geometric.2.2.2.2.1 p.mu
  have hp : M.present t (QuotientGroup.mk (1 : centre A)) = (C.pair p).mu := by
    rw [M.present_mk, Subgroup.coe_one, mul_one, ht, C.mu]
  ext z
  rw [(h F M.coords Y).2.1 (C.pair p) t _ hp z]
  apply and_congr
  · apply forall_congr'
    intro a
    apply imp_congr_left
    change ((¬ a.toRoot.Long ∧ M.norm a t = 1) ∨ (a.toRoot.Long ∧ M.norm a t = -1)) ↔
      a.active p.mu
    rw [M.norm_apply, ht]
    by_cases hl : a.toRoot.Long <;> simp [EndoscopicTorus.OrbitRoot.active, hl]
  · exact forall_congr' fun σ => by rw [omega_eq_value]

private theorem fixedOrigin_iff (M : Model A D) (m : A.T.Target) :
    FixedOrigin M.coords m ↔ CentralPoint (A := A) m D := by
  change ((∃ e : Origin A, m = M.present 1 e) ∧ ∀ σ, M.base σ m = m) ↔ _
  apply and_congr
  · constructor
    · rintro ⟨e, he⟩
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective e
      rw [M.present_mk, one_mul] at he
      exact ⟨z, he.symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨QuotientGroup.mk z, by rw [M.present_mk, one_mul, hz]⟩
  · exact forall_congr' fun σ => by rw [M.base_apply, inv_mul_eq_iff_eq_mul]

/-- A lift of the Weyl element acts by conjugation, fixing the geometric centre. -/
private theorem act_central (M : Model A D) (z : centre A) (w : A.T.weyl) :
    M.coords.act w (A.T.conorm z.val) = A.T.conorm z.val := by
  obtain ⟨n, hn⟩ := w.property
  have hz : A.T.Represents (A.T.incl z.val) (A.T.conorm z.val) := ⟨_, rfl, rfl⟩
  have hc : A.T.incl z.val ∈ Subgroup.center (Geom L.group) := z.property
  have hr := hn.represents hz
  rw [Subgroup.mem_center_iff.mp hc n, mul_inv_cancel_right] at hr
  exact A.T.represents_unique A.geometric hr hz

private theorem central_iff (C : Comparison M) (p : MW.Raw A D) :
    (C.pair p).classOf ∈ centralClasses M.coords ↔ CentralPoint (A := A) p.mu D := by
  rw [← C.mu p, ← fixedOrigin_iff M]
  refine ⟨?_, fun h => ⟨C.pair p, rfl, h⟩⟩
  rintro ⟨q, he, hq⟩
  obtain ⟨z, hz⟩ := ((fixedOrigin_iff M q.mu).mp hq).1
  have hf : ∀ w, M.coords.act w q.mu = q.mu := by
    intro w
    rw [← hz]
    exact act_central M z w
  rwa [Pair.mu_of_class_eq (C.pair p) q hf he.symm]

/-- Transport the representative and its central-class test along the same equality. -/
private theorem reindex_pair {B : Coordinates F} (C : Comparison M) (e : M.coords = B)
    (p : MW.Raw A D) :
    (reindex e (C.pair p).classOf ∈ centralClasses B ↔ CentralPoint (A := A) p.mu D) ∧
    ∃ q : Pair B, q.classOf = reindex e (C.pair p).classOf ∧ q.mu = reindexMu e p.mu ∧
      ∀ σ, q.omega σ = reindexW e (value p σ) := by
  cases e
  exact ⟨central_iff C p, C.pair p, rfl, C.mu p, omega_eq_value C p⟩

variable {V : Finset (Place F)} {I : Input F V} {P : I.Parameters}

/-- The torus coordinates of all representatives of a restricted class form a Weyl orbit. -/
private theorem good_iff (R : P.Outside)
    (hg : ∀ (v : FinitePlace F) (w : (R.target v).W),
      IsLocallyConstant (fun σ => (R.target v).gal σ w)) (q : Pair P.source) :
    R.Good q.classOf ↔ GoodOrbit R q.mu := by
  constructor
  · intro h v hv w t u ht a
    let p := (R.restriction v).onPair q
    have he : p.classOf = (Chambers.transport (hg v) p w).classOf := by
      apply Quot.sound
      exact ⟨w, rfl, fun σ => ⟨1, Subgroup.one_mem _, (one_mul _).symm⟩⟩
    exact h v hv _ _ ⟨Chambers.transport (hg v) p w, t, u, a, he.symm, ht, rfl, Iff.rfl⟩
  · rintro h v hv z b ⟨p, t, u, a, hp, ht, rfl, hb⟩
    obtain ⟨w, hw, _⟩ := (Pair.classOf_eq_iff ((R.restriction v).onPair q) p).mp hp.symm
    rw [hb]
    exact h v hv w t u (ht.trans hw.symm) a

/-- For a restriction the shift is trivial, even before choosing local chambers. -/
private theorem level_iff (R : P.Outside) (B : R.Charts) (e : M.coords = P.source)
    (p : MW.Raw A D) (q : Pair P.source) (hm : q.mu = reindexMu e p.mu)
    (hw : ∀ σ, q.omega σ = reindexW e (value p σ)) :
    (∀ (v : FinitePlace F) (h : (Sum.inr v : Place F) ∉ V),
      (B v h).Integral ((R.restriction v).onStab q.classOf) ∧
      LevelChart.Inertial v ((R.restriction v).onStab q.classOf)) ↔ LevelTests R B e p := by
  refine forall_congr' fun v => forall_congr' fun h => ?_
  let r := R.restriction v
  change (B v h).Integral (r.onPair q).classOf ∧ LevelChart.Inertial v (r.onPair q).classOf ↔ _
  rw [(B v h).integral_iff, (B v h).inertial_iff]
  simp only [r, Change.onPair, hm, hw, (R.isRestriction v).2, mul_one]

open Global.AdelicGroupPoints

private theorem centre_trivial_iff (h : CentralCharacterStatement)
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom] [IsAffine H.X.left]
    (χ : Character H) :
    Trivial χ (center H) ↔ ∀ v, LocallyTrivial χ (center H) v := by
  obtain ⟨Z, j, hj, hr⟩ := center_hasClosedRepresentative (G := H)
  exact h.1 F H χ (center H) ⟨Z, j, hr, hj⟩

attribute [local instance] Input.fullGroupSmooth Input.fullGroupAffine

/-- Transport the second central restriction through the local centre equivalences. -/
private theorem rational_iff (h : CentralCharacterStatement) (K : P.Characters)
    (hk : K.RationalComparison) (b : I.Point) :
    K.Admissible (P.chi ⟨_, Set.mem_range_self b⟩) ↔
      Trivial K.omega (twistedCenter I.X.twist) ∧
      Trivial (pullback K.omega (Input.connectedInclusion (A := I) b))
        (center (Input.connectedGroup (A := I) b)) := by
  let x := P.chi ⟨_, Set.mem_range_self b⟩
  let H := Input.connectedGroup (A := I) b
  let := (K.reductive x).isAffineHom
  let := isAffine_of_isAffineHom (K.group x).X.hom
  let := isAffine_of_isAffineHom H.X.hom
  unfold Characters.Admissible
  apply and_congr_right'
  rw [centre_trivial_iff h (K.group x), centre_trivial_iff h H]
  apply forall_congr'
  intro v
  obtain ⟨e, he⟩ := hk b v
  constructor
  · intro hlocal g hg
    have hv := he (e.symm ⟨g, hg⟩)
    rw [e.apply_symm_apply] at hv
    exact hv.symm.trans (hlocal _ (e.symm ⟨g, hg⟩).property)
  · intro hlocal g hg
    exact (he ⟨g, hg⟩).trans (hlocal _ (e ⟨g, hg⟩).property)

/-- The coordinate comparisons on all parameters and the two restrictions at rational classes. -/
theorem parameterTests : ParameterTestsStatement := by
  intro hell hchar
  constructor
  · intro F _ _ L G θ A D M C p
    dsimp only
    rw [C.phi_mk]
    refine ⟨fun Y => ?_, central_iff C p.val⟩
    rw [(hell F M.coords Y).2.2.1, fixedCentre_eq hell C Y]
  intro F _ _ V I P L A D M C e
  constructor
  · intro p
    dsimp only
    rw [C.phi_mk]
    obtain ⟨hc, q, he, hm, hw⟩ := reindex_pair C e p.val
    refine ⟨and_congr Iff.rfl hc, ?_⟩
    intro R hg
    rw [← he, ← hm]
    have hgood := good_iff R hg q
    refine ⟨hgood, fun B hB => ?_⟩
    have ht := level_iff R B e p.val q hm hw
    exact ⟨fun h => ⟨hgood.mp h.1, ht.mp ((hB _ h.1).mp h)⟩,
      fun h => (hB _ (hgood.mpr h.1)).mpr (ht.mpr h.2)⟩
  · intro J K hk a
    dsimp only
    rw [J.ordinary, J.classes_mk]
    exact rational_iff hchar K hk (J.point a)

end Langlands.Stabilization.Descent.PrenormParameters
