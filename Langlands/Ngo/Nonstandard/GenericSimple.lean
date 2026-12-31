import Langlands.Ngo.Nonstandard.DiscDiscriminant
import Langlands.Ngo.Hitchin.SmoothCurveFormalDisc

/-! # Simple discriminant zeros away from the prescribed jets -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct Order
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open CommRingCat (ofHom)
open scoped ENat CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard.CameralChartData
open Hitchin DeltaCodimension
attribute [local instance] affine finiteI characters cocharacters freeM finiteM freeN finiteN red
  group finiteΘ finiteP etale onto finite_weylGroup CameralJetCoordinates.finite
  CameralJetCoordinates.add CameralJetCoordinates.mod CameralJetCoordinates.finV
  LinearJetFiber.addV LinearJetFiber.modV LinearJetFiber.finV LinearJetFiber.addW LinearJetFiber.modW

variable {k Ω : Type u} [Field k] [Field Ω] {X A : Over (Spec (.of k))}
    (H : CameralChartData.{u,v,w,z} X) {D : LineBundle X.left} {n N : ℕ}
    {σ : Spec (.of Ω) ⟶ Spec (.of k)}

/-- On some arc in the fibre through `x`, the discriminant has nonzero
constant or linear coefficient. This test uses no formal coordinate. -/
def SimpleAt (p : Parameter X (H.E.twistedBase D) (Over.mk σ)) (x : Spec (.of Ω) ⟶ X.left) : Prop :=
  ∃ (f : Spec (.of (PowerSeries Ω)) ⟶ X.left) (j : Over.mk f ⟶ family X (Over.mk σ))
    (r : LineFrame D (Over.mk f)),
    j.left ≫ projection X (Over.mk σ) = Spec.map (ofHom (PowerSeries.C (R := Ω))) ∧
    Spec.map (ofHom (PowerSeries.constantCoeff (R := Ω))) ≫ f = x ∧
    ((Scheme.ΓSpecIso (.of (PowerSeries Ω))).hom
      ((discriminantSection H.E p).value j r)).order < 2

variable {H} {e : (schemeYoneda (Spec (.of k))).obj A ≅ base X (H.E.twistedBase D)}
    {b : Spec (.of Ω) ⟶ A.left} {x : Spec (.of Ω) ⟶ X.left}

theorem simpleAt_of_disc {K : Type u} [Field K] {t : Spec (.of K) ⟶ Spec (.of k)}
    (φ : K →+* Ω) (d : FormalDisc X t) (r : LineFrame D (Over.mk d.toCurve))
    (hb : b ≫ A.hom = Spec.map (ofHom φ) ≫ t) (hx : Spec.map (ofHom φ) ≫ d.point = x)
    (hz : (H.discDiscriminant d r φ rfl (pointSection e b hb)).order < 2) :
    H.SimpleAt (pointSection e b rfl) x := by
  suffices aux : ∀ (σ : Spec (.of Ω) ⟶ Spec (.of k)) (hσ : b ≫ A.hom = σ),
      H.SimpleAt (pointSection e b hσ) x → H.SimpleAt (pointSection e b rfl) x by
    apply aux _ hb
    refine ⟨_, Over.homMk (d.extend φ rfl) (pullback.lift_snd _ _ _),
      r.restrict (discMap d φ), pullback.lift_fst .., ?_, hz⟩
    rw [← hx, FormalDisc.point, ← Category.assoc, ← Category.assoc (Spec.map (ofHom φ)),
      ← Spec.map_comp, ← Spec.map_comp]
    congr 2
  rintro _ rfl h
  exact h

variable (H e b) (P : Fin n → (Spec (.of Ω) ⟶ X.left))

/-- The distinct marked points and their jets can be read over every
algebraically closed intermediate field. The charts may vary with the field. -/
def RationalMarks (I : Type u) (N : ℕ) : Prop :=
  Function.Injective P ∧
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (φ : K →+* Ω) (t : Spec (.of K) ⟶ Spec (.of k))
    (hb : b ≫ A.hom = Spec.map (ofHom φ) ≫ t),
    ∃ (δ : Fin n → FormalDisc X t) (τ : ∀ i, DiscTrivialization (H.E.twistedBase D) (δ i) I),
      (∀ i, Spec.map (ofHom φ) ≫ (δ i).point = P i) ∧
      ∀ i, ∃ w : I × Fin N → K,
        (fun j => jetTuple φ rfl δ τ (pointSection e b hb) (i, j)) = φ ∘ w

variable {H e b P}

theorem RationalMarks.contact [SmoothOfRelativeDimension 1 X.hom] {I : Type u}
    (marks : H.RationalMarks e b P I N) (r : I ≃ Fin (Module.finrank ℤ H.M))
    (hx : x ≫ X.hom = b ≫ A.hom) (away : x ∉ Set.range P)
    (bad : ¬ H.SimpleAt (pointSection e b rfl) x) : MovingJet.HasContact e I n N b := by
  refine ⟨x, hx, ?_⟩
  intro K _ _ φ t y hb hy hxy
  obtain ⟨δ, τ, centres, jets⟩ := marks.2 K φ t hb
  obtain ⟨d, hd⟩ := smoothCurveFormalDisc k X K t y hy
  obtain ⟨l⟩ := DiscCover.lineFrame d.toCurve D
  obtain ⟨a, f, hf, ha⟩ := H.discriminantChart d l r
  refine ⟨d, a, f, hd, hf, ?_, δ, τ, ?_, ?_, jets⟩
  · rw [ha]
    exact le_of_not_gt (fun hz => bad (simpleAt_of_disc φ d l hb (by rw [hd, hxy]) hz))
  · intro i j hij
    change (δ i).point = (δ j).point at hij
    apply marks.1
    rw [← centres, ← centres, hij]
  · rintro ⟨i, hi⟩
    change (δ i).point = y at hi
    exact away ⟨i, by rw [← centres, hi, hxy]⟩

/-- A point of the prescribed coheight is simple away from any rational
marks of that size, provided joint evaluation with one more point is flat. -/
theorem simple_of_coheight [Finite k] [SmoothOfRelativeDimension 1 X.hom]
    [IsLocallyNoetherian A.left] [IsAlgClosed Ω] (hN : 2 ≤ N)
    (hb : coheight (b (IsLocalRing.closedPoint Ω)) = (H.jetCost n N : ℕ∞))
    (hf : ∀ I : Type u, MovingJet.JointFlat e I n N) {I : Type u} [Fintype I]
    (r : Fintype.card I = Module.finrank ℤ H.M) (marks : H.RationalMarks e b P I N)
    (hx : x ≫ X.hom = b ≫ A.hom) (away : x ∉ Set.range P) :
    H.SimpleAt (pointSection e b rfl) x := by
  by_contra bad
  let u := Fintype.equivFinOfCardEq r
  have h := ((marks.contact u hx away bad).failure hN).cost (hf I)
  rw [hb, jetCost, Fintype.card_prod, Fintype.card_fin, r] at h
  exact (not_le_of_gt (show ((n * (Module.finrank ℤ H.M * N) : ℕ) : ℕ∞) <
    ((n * (Module.finrank ℤ H.M * N) : ℕ) : ℕ∞) + 1 by exact_mod_cast Nat.lt_succ_self _)) h

/-- On a sufficiently positive twist the geometric generic point avoids
all images with the degree gap. It is simple away from the marked points
for every representation with rational marked jets. -/
theorem simpleThreshold [Finite k] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (H : CameralChartData.{u,v,w,z} X) (n N : ℕ) (hN : 2 ≤ N) :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ J : CameralJetCoordinates X (H.E.twistedBase D) n N, Function.Surjective J.ev ∧
      ∀ (h : Function.Surjective J.ev) (w₀ : J.Index → k),
        ¬ LeviImage.Parametrized (Curve.degree X D).toNat (J.fiber h w₀).generic ∧
        ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
          (e : (schemeYoneda (Spec (.of k))).obj (J.ambient h w₀) ≅ base X (H.E.twistedBase D))
          (b : Spec (.of Ω) ⟶ (J.ambient h w₀).left), b (IsLocalRing.closedPoint Ω) = (J.fiber h w₀).generic →
          ∀ (P : Fin n → (Spec (.of Ω) ⟶ X.left)) (I : Type u) [Fintype I],
            Fintype.card I = Module.finrank ℤ H.M → H.RationalMarks e b P I N →
            ∀ x : Spec (.of Ω) ⟶ X.left, x ≫ X.hom = b ≫ (J.ambient h w₀).hom →
              x ∉ Set.range P → H.SimpleAt (pointSection e b rfl) x := by
  obtain ⟨d, hd⟩ := H.jetThreshold n N
  obtain ⟨d', hd'⟩ := H.movingThreshold n N
  refine ⟨max (max d d') ((H.jetCost n N : ℤ) + 1), ?_⟩
  intro D hD J
  refine ⟨hd D (by omega) J, ?_⟩
  intro h w₀
  have ht := J.coheight_fiber h w₀
  rw [← H.jetCost_eq J] at ht
  constructor
  · intro hbad
    have he := hbad.bound.trans_eq ht
    have : (Curve.degree X D).toNat ≤ H.jetCost n N := by exact_mod_cast he
    omega
  · intro Ω _ _ e b hb P I _ hi marks x hx away
    have : IsLocallyNoetherian (J.ambient h w₀).left :=
      inferInstanceAs (IsLocallyNoetherian (Spec (.of (MvPolynomial (J.fiber h w₀).σ k))))
    refine simple_of_coheight hN ?_ (hd' D (by omega) _ e) hi marks hx away
    rw [hb, ht]

/-- With no marked jets one only needs coheight zero in a locally
Noetherian representing scheme, without any choice of section coordinates. -/
theorem unmarkedThreshold [Finite k] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] (H : CameralChartData.{u,v,w,z} X) :
    ∃ d : ℤ, ∀ D : LineBundle X.left, d ≤ Curve.degree X D →
      ∀ (A : Over (Spec (.of k))) [IsLocallyNoetherian A.left]
        (e : (schemeYoneda (Spec (.of k))).obj A ≅ base X (H.E.twistedBase D))
        (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ A.left),
        coheight (b (IsLocalRing.closedPoint Ω)) = 0 →
        ∀ x : Spec (.of Ω) ⟶ X.left, x ≫ X.hom = b ≫ A.hom → H.SimpleAt (pointSection e b rfl) x := by
  obtain ⟨d, hd⟩ := H.movingThreshold 0 2
  refine ⟨d, ?_⟩
  intro D hD A _ e Ω _ _ b hb x hx
  let P : Fin 0 → (Spec (.of Ω) ⟶ X.left) := Fin.elim0
  have marks : H.RationalMarks e b P (ToralDisc.Index H.M) 2 := by
    refine ⟨Function.injective_of_subsingleton P, ?_⟩
    intro K _ _ φ t h
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  refine simple_of_coheight le_rfl ?_ (hd D hD A e) ?_ marks hx ?_
  · simp [hb, jetCost]
  · simp [ToralDisc.Index]
  · rintro ⟨i, -⟩
    exact i.elim0

end Langlands.Ngo.Nonstandard.CameralChartData
