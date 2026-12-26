import Langlands.Endoscopy.Weighted.DiagramWeylQuotient
import Langlands.Endoscopy.Weighted.DiagramTorsionCoordinateProof
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.GroupScheme.Rational.ParabolicCocharacterConjugacy
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Torus.PointsTensorGalois
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # Proof that a Weyl change keeps the central cocycle and the rational locus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField LocalGalois.Separable GaloisPointComparison

universe u v

namespace DiagramWeylQuotient

section Groups

variable {G H C T U Γ : Type*} [Group G] [Group H] [Group C] [Group T] [Group U]

/-- Elementwise form of `R.map (MulAut.conj n) = R`. -/
theorem map_conj_eq_iff (R : Subgroup C) (n : C) :
    R.map (MulAut.conj n).toMonoidHom = R ↔ ∀ r, n * r * n⁻¹ ∈ R ↔ r ∈ R := by
  constructor
  · intro h r
    constructor
    · intro hr
      rw [← h] at hr
      obtain ⟨r', hr', e⟩ := hr
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at e
      have : r' = r := by simpa using e
      exact this ▸ hr'
    · intro hr
      rw [← h]
      exact ⟨r, hr, rfl⟩
  · intro h
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact (h r).2 hr
    · intro hy
      refine ⟨n⁻¹ * y * n, (h _).1 ?_, ?_⟩
      · simpa [mul_assoc] using hy
      · simp [mul_assoc]

/-- Elements normalizing a subgroup are closed under products. -/
theorem normalizes_mul {R : Subgroup C} {a b : C}
    (ha : R.map (MulAut.conj a).toMonoidHom = R) (hb : R.map (MulAut.conj b).toMonoidHom = R) :
    R.map (MulAut.conj (a * b)).toMonoidHom = R := by
  rw [map_conj_eq_iff] at ha hb ⊢
  intro r
  rw [← hb r, ← ha (b * r * b⁻¹)]
  simp [mul_assoc]

/-- Elements normalizing a subgroup are closed under inverses. -/
theorem normalizes_inv {R : Subgroup C} {a : C}
    (ha : R.map (MulAut.conj a).toMonoidHom = R) :
    R.map (MulAut.conj a⁻¹).toMonoidHom = R := by
  rw [map_conj_eq_iff] at ha ⊢
  intro r
  rw [← ha (a⁻¹ * r * a⁻¹⁻¹)]
  simp [mul_assoc]

/-- The fixed-group Weyl actions are closed under composition. -/
theorem fixedWeyl_mul {R : Subgroup C} {v : C →* G} {i : T →* G} {w₁ w₂ : MulAut T}
    (h₁ : w₁ ∈ diagramFixedWeyl R v i) (h₂ : w₂ ∈ diagramFixedWeyl R v i) :
    w₁ * w₂ ∈ diagramFixedWeyl R v i := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₁ * n₂, normalizes_mul hn₁ hn₂, fun x => ?_⟩
  change i (w₁ (w₂ x)) = _
  rw [e₁, e₂]
  simp [map_mul, mul_assoc]

/-- The fixed-group Weyl actions are closed under inverses. -/
theorem fixedWeyl_inv {R : Subgroup C} {v : C →* G} {i : T →* G} {w : MulAut T}
    (h : w ∈ diagramFixedWeyl R v i) : w⁻¹ ∈ diagramFixedWeyl R v i := by
  obtain ⟨n, hn, e⟩ := h
  refine ⟨n⁻¹, normalizes_inv hn, fun x => ?_⟩
  have h1 := e (w⁻¹ x)
  rw [MulAut.apply_inv_self, MulAut.conj_apply] at h1
  rw [h1, map_inv, MulAut.conj_apply]
  simp [mul_assoc]

section Action

variable [Group Γ] [MulDistribMulAction Γ C] [MulDistribMulAction Γ G] [MulDistribMulAction Γ T]
  [MulDistribMulAction Γ H] [MulDistribMulAction Γ U]

/-- The Galois conjugate of an element normalizing a Galois-stable subgroup normalizes it. -/
theorem normalizes_smul {R : Subgroup C} (hR : ∀ (s : Γ) r, s • r ∈ R ↔ r ∈ R) (s : Γ) {n : C}
    (h : R.map (MulAut.conj n).toMonoidHom = R) :
    R.map (MulAut.conj (s • n)).toMonoidHom = R := by
  rw [map_conj_eq_iff] at h ⊢
  intro r
  have e : (s • n) * r * (s • n)⁻¹ = s • (n * (s⁻¹ • r) * n⁻¹) := by
    rw [smul_mul', smul_mul', smul_inv', smul_inv_smul]
  rw [e, hR, h, hR]

/-- Galois conjugation preserves the fixed-group Weyl actions when the maps are equivariant. -/
theorem fixedWeyl_smul {R : Subgroup C} {v : C →* G} {i : T →* G}
    (hR : ∀ (s : Γ) r, s • r ∈ R ↔ r ∈ R) (hv : ∀ (s : Γ) c, v (s • c) = s • v c)
    (hi : ∀ (s : Γ) t, i (s • t) = s • i t) (s : Γ) {w : MulAut T}
    (hw : w ∈ diagramFixedWeyl R v i) :
    MulDistribMulAction.toMulAut Γ T s * w * (MulDistribMulAction.toMulAut Γ T s)⁻¹ ∈
      diagramFixedWeyl R v i := by
  obtain ⟨n, hn, e⟩ := hw
  refine ⟨s • n, normalizes_smul hR s hn, fun x => ?_⟩
  rw [← map_inv (MulDistribMulAction.toMulAut Γ T) s, MulAut.mul_apply, MulAut.mul_apply,
    MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulAut_apply]
  change i (s • w (s⁻¹ • x)) = _
  rw [hi, e, hi,
    MulAut.conj_apply, MulAut.conj_apply, hv, smul_mul', smul_mul', smul_inv', smul_inv_smul]

/-- The Weyl comparison survives replacing the projection `q` by
`W'⁻¹ ∘ q ∘ W⁻¹`, for a fixed-group Weyl action `W` and an endoscopic
conjugation `W'`. -/
theorem weyl_of {σ : Γ} {R : Subgroup C} {v : C →* G} {i : T →* G} {j : U →* H}
    {q q' : T →* U} {Wa : MulAut T} {W'a : MulAut U} {m : H}
    (hq' : ∀ x, q' x = W'a⁻¹ (q (Wa⁻¹ x)))
    (hD : DiagramWeylComparison σ R v i j q)
    (hR : ∀ (s : Γ) r, s • r ∈ R ↔ r ∈ R)
    (hv : ∀ (s : Γ) c, v (s • c) = s • v c) (hi : ∀ (s : Γ) t, i (s • t) = s • i t)
    (hj : ∀ (s : Γ) u, j (s • u) = s • j u) (hjinj : Function.Injective j)
    (hW : Wa ∈ diagramFixedWeyl R v i) (hW' : ∀ z, j (W'a z) = m * j z * m⁻¹) :
    DiagramWeylComparison σ R v i j q' := by
  have hW'inv : ∀ z, j (W'a⁻¹ z) = m⁻¹ * j z * m := by
    intro z
    have h := hW' (W'a⁻¹ z)
    rw [MulAut.apply_inv_self] at h
    rw [h]
    group
  have hm : j.range.map (MulAut.conj m).toMonoidHom = j.range := by
    rw [map_conj_eq_iff]
    intro r
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨W'a⁻¹ z, ?_⟩
      rw [hW'inv, hz]
      group
    · rintro ⟨z, rfl⟩
      exact ⟨W'a z, hW' z⟩
  have hjR : ∀ (s : Γ) u, s • u ∈ j.range ↔ u ∈ j.range := by
    intro s u
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨s⁻¹ • z, by rw [hj, hz, inv_smul_smul]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨s • z, hj s z⟩
  refine ⟨hD.torus, ?_, ?_⟩
  · obtain ⟨wD, hwD, hfD⟩ := hD.frobenius
    set Wσ := MulDistribMulAction.toMulAut Γ T σ * Wa⁻¹ *
      (MulDistribMulAction.toMulAut Γ T σ)⁻¹ with hWσdef
    have hWσ : Wσ ∈ diagramFixedWeyl R v i := fixedWeyl_smul hR hv hi σ (fixedWeyl_inv hW)
    have hWσapp : ∀ y, σ • Wa⁻¹ y = Wσ (σ • y) := by
      intro y
      rw [hWσdef, ← map_inv (MulDistribMulAction.toMulAut Γ T) σ, MulAut.mul_apply,
        MulAut.mul_apply, MulDistribMulAction.toMulAut_apply,
        MulDistribMulAction.toMulAut_apply]
      change σ • Wa⁻¹ y = σ • Wa⁻¹ (σ⁻¹ • σ • y)
      rw [inv_smul_smul]
    have hσm := normalizes_smul hjR σ hm
    obtain ⟨w₃, hw₃, hl₃⟩ := hD.lift _ (normalizes_mul hm (normalizes_inv hσm))
    refine ⟨Wa * w₃ * wD * Wσ,
      fixedWeyl_mul (fixedWeyl_mul (fixedWeyl_mul hW hw₃) hwD) hWσ, fun x => ?_⟩
    apply hjinj
    rw [hq', hq']
    simp only [MulAut.mul_apply, MulAut.inv_apply_self]
    rw [hj, hW'inv, hW'inv, ← hl₃, smul_mul', smul_mul', smul_inv', ← hj, hfD, hWσapp,
      MulAut.conj_apply]
    group
  · intro y hy
    obtain ⟨w₂, hw₂, hl₂⟩ := hD.lift _ (normalizes_mul (normalizes_mul hm hy) (normalizes_inv hm))
    refine ⟨Wa * w₂ * Wa⁻¹, fixedWeyl_mul (fixedWeyl_mul hW hw₂) (fixedWeyl_inv hW),
      fun x => ?_⟩
    rw [hq', hq']
    simp only [MulAut.mul_apply, MulAut.inv_apply_self]
    rw [hW'inv, hW'inv, ← hl₂, MulAut.conj_apply, MulAut.conj_apply]
    group

end Action

/-- The quotient description survives replacing `q` by `W'⁻¹ ∘ q ∘ W⁻¹`
when `W` commutes with the endomorphism `a`. -/
theorem quotient_of {q q' : T →* U} {a : T →* T} {Wa : MulAut T} {W'a : MulAut U}
    (hq' : ∀ x, q' x = W'a⁻¹ (q (Wa⁻¹ x)))
    (hq : Function.Surjective q ∧ ∀ x, q x = 1 ↔ ∃ y, x = y * (a y)⁻¹)
    (hcomm : ∀ y, Wa (a y) = a (Wa y)) :
    Function.Surjective q' ∧ ∀ x, q' x = 1 ↔ ∃ y, x = y * (a y)⁻¹ := by
  refine ⟨fun u => ?_, fun x => ?_⟩
  · obtain ⟨t, ht⟩ := hq.1 (W'a u)
    exact ⟨Wa t, by rw [hq', MulAut.inv_apply_self, ht, MulAut.inv_apply_self]⟩
  · rw [hq', MulEquiv.map_eq_one_iff, hq.2]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Wa y, ?_⟩
      have hx : x = Wa (Wa⁻¹ x) := (MulAut.apply_inv_self _ Wa x).symm
      rw [hx, hy, map_mul, map_inv, hcomm]
    · rintro ⟨y, rfl⟩
      refine ⟨Wa⁻¹ y, ?_⟩
      have h := hcomm (Wa⁻¹ y)
      rw [MulAut.apply_inv_self] at h
      have h' : Wa⁻¹ (a y) = a (Wa⁻¹ y) := by
        rw [← h, MulAut.inv_apply_self]
      rw [map_mul, map_inv, h']

/-- A central point fixed by both conjugations has the same image. -/
theorem cocycle_of {q q' : T →* U} {i : T →* G} {j : U →* H} {Wa : MulAut T} {W'a : MulAut U}
    {g : G} {m : H} (hq' : ∀ x, q' x = W'a⁻¹ (q (Wa⁻¹ x)))
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hW : ∀ y, i (Wa y) = g * i y * g⁻¹) (hW' : ∀ z, j (W'a z) = m * j z * m⁻¹)
    {z : T} (hz : i z ∈ Subgroup.center G) (hz' : j (q z) ∈ Subgroup.center H) :
    q' z = q z := by
  have h1 : Wa z = z := hi (by
    rw [hW, Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right])
  have h2 : W'a (q z) = q z := hj (by
    rw [hW', Subgroup.mem_center_iff.mp hz' m, mul_inv_cancel_right])
  have h1' : Wa⁻¹ z = z := by
    conv_lhs => rw [← h1]
    exact MulAut.inv_apply_self _ Wa z
  have h2' : W'a⁻¹ (q z) = q z := by
    conv_lhs => rw [← h2]
    exact MulAut.inv_apply_self _ W'a (q z)
  rw [hq', h1', h2']

/-- The inverse of an equivariant automorphism is equivariant. -/
theorem inv_apply_smul {Γ' : Type*} [SMul Γ' T] {Wa : MulAut T} {τ : Γ'}
    (hW : ∀ x, Wa (τ • x) = τ • Wa x) (x : T) : Wa⁻¹ (τ • x) = τ • Wa⁻¹ x := by
  apply Wa.injective
  rw [MulAut.apply_inv_self, hW, MulAut.apply_inv_self]

/-- Inertia equivariance survives replacing `q` by `W'⁻¹ ∘ q ∘ W⁻¹`. -/
theorem inertia_of {Γ' : Type*} [SMul Γ' T] [SMul Γ' U] {q q' : T →* U}
    {Wa : MulAut T} {W'a : MulAut U} (hq' : ∀ x, q' x = W'a⁻¹ (q (Wa⁻¹ x))) {τ : Γ'}
    (hq : ∀ x, τ • q x = q (τ • x)) (hW : ∀ x, Wa (τ • x) = τ • Wa x)
    (hW' : ∀ z, W'a (τ • z) = τ • W'a z) (x : T) : τ • q' x = q' (τ • x) := by
  rw [hq', hq', inv_apply_smul hW, ← hq, inv_apply_smul hW']

end Groups

section Points

open DiagramTorsionCoordinate

/-- The coefficient points of an isomorphism of base-changed tori. -/
def isoPoints {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T') :
    affinePoints T.toGrp (CommAlgCat.of F K) ≃* affinePoints T'.toGrp (CommAlgCat.of F K) where
  toFun := diagramExtensionPoints (G := T.toGrp) (H := T'.toGrp) (CommGroupScheme.groupHom c.hom)
  invFun := diagramExtensionPoints (G := T'.toGrp) (H := T.toGrp) (CommGroupScheme.groupHom c.inv)
  left_inv y := ext_hom_inv c.symm y
  right_inv y := ext_hom_inv c y
  map_mul' := map_mul _

/-- A homomorphism defined over `F` has a Galois-stable image. -/
theorem smul_mem_range_iff {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (s : SeparableClosure F ≃ₐ[F] SeparableClosure F)
    (y : H.affinePoints (CommAlgCat.of F (SeparableClosure F))) :
    s • y ∈ (G.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F))).range ↔
      y ∈ (G.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F))).range := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨s⁻¹ • z, by rw [UnramifiedTwistAlignment.equivariant, hz, inv_smul_smul]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨s • z, UnramifiedTwistAlignment.equivariant f s z⟩

/-- Cancelling two inverse pairs in a composite. -/
theorem comp_cancel {𝒞 : Type*} [Category 𝒞] {X Y Y' Z Z' W : 𝒞} (f : X ⟶ Y) (a : Y ⟶ Y')
    (b : Y' ⟶ Y) (ξ : Y ⟶ Z) (c : Z ⟶ Z') (d : Z' ⟶ Z) (g : Z ⟶ W) (hab : a ≫ b = 𝟙 _)
    (hcd : c ≫ d = 𝟙 _) : f ≫ ξ ≫ g = (f ≫ a) ≫ (b ≫ ξ ≫ c) ≫ (d ≫ g) := by
  simp [reassoc_of% hab, reassoc_of% hcd]

/-- Two squares through a monomorphism force two endomorphisms to commute. -/
theorem comm_of_mono {𝒞 : Type*} [Category 𝒞] {X Y : 𝒞} {w a : X ⟶ X} {t : X ⟶ Y}
    {θ c : Y ⟶ Y} (ht : ∀ f g : X ⟶ X, f ≫ t = g ≫ t → f = g) (hc : w ≫ t = t ≫ c)
    (hr : a ≫ t = t ≫ θ) (hθ : c ≫ θ = θ ≫ c) : w ≫ a = a ≫ w := by
  apply ht
  simp only [Category.assoc]
  rw [hr, reassoc_of% hc, hθ, ← reassoc_of% hr, hc]

/-- Composing an intertwiner with an endomorphism commuting with the target action. -/
theorem intertwine_comp {𝒞 : Type*} [Category 𝒞] {X Y : 𝒞} {b : X ⟶ X} {c : X ⟶ Y}
    {w a : Y ⟶ Y} (h1 : b ≫ c = c ≫ a) (h2 : w ≫ a = a ≫ w) : b ≫ (c ≫ w) = (c ≫ w) ≫ a := by
  rw [← Category.assoc, h1, Category.assoc, ← h2, Category.assoc]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- On geometric points the new projection is `w'⁻¹ ∘ ξ ∘ w⁻¹`. -/
theorem projection_apply (A : DiagramWeylMove Q) (x : affinePoints D.T.toGrp 𝔸) :
    diagramExtensionPoints A.projection x =
      (isoPoints A.w')⁻¹ (diagramExtensionPoints D.ξ ((isoPoints A.w)⁻¹ x)) := by
  unfold DiagramWeylMove.projection
  exact (ext_comp (K := Ω) (G := D.T.toGrp) (H := D.T.toGrp) (L := D.U.toGrp) _ _ x).trans
    (ext_comp (K := Ω) (G := D.T.toGrp) (H := D.U.toGrp) (L := D.U.toGrp) _ _ _)

/-- The base change of the reference torus is a monomorphism of group schemes. -/
theorem cancel_baseChange_t (D : DiagramReference F)
    (f g : (𝔹).obj D.T.toGrp ⟶ (𝔹).obj D.T.toGrp)
    (h : f ≫ (𝔹).map D.t = g ≫ (𝔹).map D.t) : f = g := by
  have : Mono ((𝔹).map D.t).hom.hom :=
    (IsClosedSubgroup.baseChange (algebraBaseMap F Ω) D.maxT.2.1).mono_overHom
  apply hom_ext_points
  intro T x
  apply (cancel_mono ((𝔹).map D.t).hom.hom).mp
  have e := congrArg (fun φ => x ≫ φ.hom.hom) h
  simpa only [Grp.comp_hom_hom, Category.assoc] using e

/-- Points of the pinned fixed group are fixed by `θ`. -/
theorem theta_fixes (D : DiagramReference F) (x : D.C.affinePoints 𝔸) :
    D.G.affinePointsTarget D.θ.asIso.hom 𝔸 (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 x) =
      D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 x := by
  have h : (D.p ≫ D.i ≫ D.incl) ≫ D.θ.asIso.hom = D.p ≫ D.i ≫ D.incl := by
    simp only [Category.assoc,
      FixedLeviCentralizerProof.comp_hom_eq_of_isConnectedFixed D.neutral]
  change (x ≫ (D.p ≫ D.i ≫ D.incl).hom.hom) ≫ D.θ.asIso.hom.hom.hom =
    x ≫ (D.p ≫ D.i ≫ D.incl).hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, h]

/-- The section over `Ω` of a point of the pinned fixed group is fixed by `θ`. -/
theorem sectionOver_theta (D : DiagramReference F) (x : D.C.affinePoints 𝔸) :
    GeometricLie.sectionOver Ω (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 x) ≫
        ((𝔹).map D.θ.asIso.hom).hom.hom =
      GeometricLie.sectionOver Ω (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 x) := by
  apply (baseChangeCoeffEquiv F Ω D.G).injective
  have h := baseChangeCoeffEquiv_map F Ω D.θ.asIso.hom
    (GeometricLie.sectionOver Ω (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 x))
  rw [rationalPoints.map_apply] at h
  rw [h, baseChangeCoeffEquiv_sectionOver, theta_fixes]

/-- Conjugation by a point of the pinned fixed group commutes with `θ`. -/
theorem inner_theta_comm (D : DiagramReference F) (x : D.C.affinePoints 𝔸) :
    (((𝔹).obj D.G).innerIso (GeometricLie.sectionOver Ω
        (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 x))).hom ≫ (𝔹).map D.θ.asIso.hom =
      (𝔹).map D.θ.asIso.hom ≫ (((𝔹).obj D.G).innerIso (GeometricLie.sectionOver Ω
        (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 x))).hom := by
  have h := comp_innerIso_hom_comp ((𝔹).map D.θ.asIso.hom)
    (GeometricLie.sectionOver Ω (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 x))
  rw [sectionOver_theta] at h
  exact h.symm

/-- The geometric Weyl action on the reference torus commutes with `α`. -/
theorem w_comm_alpha (A : DiagramWeylMove Q) :
    CommGroupScheme.groupHom A.w.hom ≫ (𝔹).map D.α.asIso.hom =
      (𝔹).map D.α.asIso.hom ≫ CommGroupScheme.groupHom A.w.hom := by
  obtain ⟨x₀, -, hc⟩ := A.fixed
  have hr : (𝔹).map D.α.asIso.hom ≫ (𝔹).map D.t = (𝔹).map D.t ≫ (𝔹).map D.θ.asIso.hom := by
    rw [← Functor.map_comp, ← Functor.map_comp, D.restrict]
  exact comm_of_mono (cancel_baseChange_t D) hc hr (inner_theta_comm D x₀)

/-- The points form of `w_comm_alpha`. -/
theorem w_comm_alpha_points (A : DiagramWeylMove Q) (y : affinePoints D.T.toGrp 𝔸) :
    isoPoints A.w (affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 y) =
      affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 (isoPoints A.w y) := by
  have e1 := ext_comp (K := Ω) (G := D.T.toGrp) (H := D.T.toGrp) (L := D.T.toGrp)
    (CommGroupScheme.groupHom A.w.hom) ((𝔹).map D.α.asIso.hom) y
  have e2 := ext_comp (K := Ω) (G := D.T.toGrp) (H := D.T.toGrp) (L := D.T.toGrp)
    ((𝔹).map D.α.asIso.hom) (CommGroupScheme.groupHom A.w.hom) y
  rw [ext_baseChange] at e1 e2
  exact e2.symm.trans ((congrArg (fun f => diagramExtensionPoints (G := D.T.toGrp)
    (H := D.T.toGrp) f y) (w_comm_alpha A)).symm.trans e1)

/-- The new source identification intertwines `β` and `α`. -/
theorem intertwine (A : DiagramWeylMove Q) :
    (𝔹).map Q.pair.β.asIso.hom ≫ CommGroupScheme.groupHom A.source.hom =
      CommGroupScheme.groupHom A.source.hom ≫ (𝔹).map D.α.asIso.hom :=
  intertwine_comp Q.intertwine (w_comm_alpha A)

section Inertia

open TorusPointsTensorGalois

omit [CharZero F] in
/-- Inertia acts trivially on the geometric cocharacters of a torus split over
the maximal unramified extension. -/
theorem inertia_fixes_cocharacter {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsSplitTorus
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj S.toGrp))
    (τ : separableInertia F) (ν : cocharacterLattice ((𝕋).obj S)) :
    cocharacterLattice.galoisRepresentation F Ω S τ.val ν = ν := by
  obtain ⟨ν', rfl⟩ :=
    (cocharacterLattice.towerExtension_bijective F (inertiaFixedField F) Ω S hS).2 ν
  have h := cocharacterLattice.towerExtension_galois F (inertiaFixedField F) Ω S hS 1 τ.val
    (fun x => by
      rw [AlgEquiv.one_apply]
      exact (mem_inertiaFixedField_iff F x).1 x.2 τ.val τ.2) ν'
  rw [map_one] at h
  exact h.symm

omit [CharZero F] in
/-- Inertia acts on a pure tensor evaluation through the unit only. -/
theorem inertia_smul_evaluation {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsSplitTorus
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj S.toGrp))
    (τ : separableInertia F) (x : Additive Ωˣ) (ν : cocharacterLattice ((𝕋).obj S)) :
    τ.val • (coefficientEvaluation F Ω S (x ⊗ₜ[ULift.{u} ℤ] ν)).toMul =
      (coefficientEvaluation F Ω S
        (Additive.ofMul (Units.map τ.val.toMonoidHom x.toMul) ⊗ₜ[ULift.{u} ℤ] ν)).toMul := by
  have h := coefficientEvaluation_galois_tmul F Ω S τ.val x ν
  rw [inertia_fixes_cocharacter hS τ ν] at h
  rw [h]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- Evaluation is natural in the cocharacter. -/
theorem ext_evaluation {S S' : CommGroupScheme (Spec (CommRingCat.of F))}
    (φ : (𝕋).obj S ⟶ (𝕋).obj S') (x : Additive Ωˣ) (ν : cocharacterLattice ((𝕋).obj S)) :
    diagramExtensionPoints (G := S.toGrp) (H := S'.toGrp) (CommGroupScheme.groupHom φ)
        (coefficientEvaluation F Ω S (x ⊗ₜ[ULift.{u} ℤ] ν)).toMul =
      (coefficientEvaluation F Ω S' (x ⊗ₜ[ULift.{u} ℤ] (ν ≫ φ))).toMul := by
  erw [ext_apply]
  rw [coefficientEvaluation_tmul, coefficientEvaluation_tmul, toMul_ofMul,
    toMul_ofMul, MulEquiv.symm_apply_apply]
  congr 1

omit [CharZero F] in
/-- Every endomorphism over `Ω` of a torus split over the maximal unramified
extension commutes with inertia on geometric points. -/
theorem inertia_comm_endo {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsSplitTorus
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj S.toGrp))
    (φ : (𝕋).obj S ⟶ (𝕋).obj S) (τ : separableInertia F) (y : affinePoints S.toGrp 𝔸) :
    diagramExtensionPoints (G := S.toGrp) (H := S.toGrp) (CommGroupScheme.groupHom φ)
        (τ.val • y) =
      τ.val • diagramExtensionPoints (G := S.toGrp) (H := S.toGrp)
        (CommGroupScheme.groupHom φ) y := by
  have hSΩ : IsSplitTorus (baseChanged F Ω S).toGrp :=
    IsSplitTorus.of_iso (StarActionFiniteStage.groupTowerIsoOf
      (algebraBaseMap F (inertiaFixedField F)) (algebraBaseMap (inertiaFixedField F) Ω)
      (algebraBaseMap F Ω) (Lie.algebraBaseMap_tower (k := F) (K := inertiaFixedField F) (L := Ω))
      S.toGrp) (hS.baseChange (algebraBaseMap (inertiaFixedField F) Ω))
  obtain ⟨t, ht⟩ := (coefficientPointEquiv F Ω S hSΩ).surjective (Additive.ofMul y)
  rw [coefficientPointEquiv_apply] at ht
  have hy : y = (coefficientEvaluation F Ω S t).toMul := by rw [ht]; rfl
  subst hy
  clear ht
  induction t using TensorProduct.inductionOn with
  | tmul x ν =>
    rw [inertia_smul_evaluation hS τ, ext_evaluation, ext_evaluation,
      inertia_smul_evaluation hS τ]
  | add a b ha hb =>
    rw [map_add, toMul_add, smul_mul', map_mul, map_mul, smul_mul', ha, hb]

omit [CharZero F] in
/-- Inertia fixes the unramified integral points of a connected reductive group. -/
theorem inertia_fixes_unramified {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (M : IntegralModel ↥𝒪[F] F G) {g : G.affinePoints 𝔸}
    (hg : g ∈ unramifiedUnit M) (τ : separableInertia F) : τ.val • g = g := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hdef := ((UnramifiedUnitLangProof.mem_unramifiedUnit_iff M g).1 hg).2
  rw [UnramifiedUnitLangProof.smul_eq_smul_of_definedOver hdef (τ := τ.val) (ρ := 1)
    (fun e he => by
      rw [AlgEquiv.one_apply]
      exact (mem_inertiaFixedField_iff F e).1 he τ.val τ.2), one_smul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- `isoPoints c` is the extension of scalars of `c` on points. -/
theorem isoPoints_apply {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    (c : (𝕋).obj S ≅ (𝕋).obj T) (y : affinePoints S.toGrp 𝔸) :
    isoPoints c y = diagramExtensionPoints (G := S.toGrp) (H := T.toGrp)
      (CommGroupScheme.groupHom c.hom) y :=
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- An isomorphism of tori realized by conjugation by a Galois-fixed point is
Galois equivariant on geometric points. -/
theorem isoPoints_galois {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    {G : GroupScheme (Spec (CommRingCat.of F))} {s : S.toGrp ⟶ G} {t : T.toGrp ⟶ G}
    {g : G.affinePoints 𝔸} {c : (𝕋).obj S ≅ (𝕋).obj T}
    (hc : GeometricLie.ConjugatesTori Ω s t g c) (ht : IsClosedSubgroup t)
    (τ : Ω ≃ₐ[F] Ω) (hg : τ • g = g) (y : affinePoints S.toGrp 𝔸) :
    isoPoints c (τ • y) = τ • isoPoints c y := by
  apply UnramifiedTwistAlignment.injective t ht
  rw [UnramifiedTwistAlignment.equivariant, isoPoints_apply, isoPoints_apply,
    conjugatesTori_apply hc, conjugatesTori_apply hc, UnramifiedTwistAlignment.equivariant,
    smul_mul', smul_mul', smul_inv', hg]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- Transport of an automorphism of `T` along an isomorphism `c : S ≅ T`. -/
theorem isoPoints_conj {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    (c : (𝕋).obj S ≅ (𝕋).obj T) (w : (𝕋).obj T ≅ (𝕋).obj T) (y : affinePoints T.toGrp 𝔸) :
    isoPoints w y = isoPoints c (diagramExtensionPoints (G := S.toGrp) (H := S.toGrp)
      (CommGroupScheme.groupHom (c.hom ≫ w.hom ≫ c.inv)) ((isoPoints c).symm y)) := by
  have e1 := ext_comp (K := Ω) (G := S.toGrp) (H := T.toGrp) (L := S.toGrp)
    (CommGroupScheme.groupHom c.hom) (CommGroupScheme.groupHom (w.hom ≫ c.inv))
    ((isoPoints c).symm y)
  have e2 := ext_comp (K := Ω) (G := T.toGrp) (H := T.toGrp) (L := S.toGrp)
    (CommGroupScheme.groupHom w.hom) (CommGroupScheme.groupHom c.inv) y
  have e3 := ext_hom_inv c
    (diagramExtensionPoints (G := T.toGrp) (H := T.toGrp) (CommGroupScheme.groupHom w.hom) y)
  have e4 : diagramExtensionPoints (G := S.toGrp) (H := T.toGrp)
      (CommGroupScheme.groupHom c.hom) ((isoPoints c).symm y) = y :=
    (isoPoints c).apply_symm_apply y
  exact e3.symm.trans
    ((congrArg (diagramExtensionPoints (G := S.toGrp) (H := T.toGrp)
      (CommGroupScheme.groupHom c.hom)) e2.symm).trans
    ((congrArg (diagramExtensionPoints (G := S.toGrp) (H := T.toGrp)
      (CommGroupScheme.groupHom c.hom)) (congrArg (diagramExtensionPoints (G := T.toGrp)
        (H := S.toGrp) (CommGroupScheme.groupHom (w.hom ≫ c.inv))) e4.symm)).trans
    (congrArg (diagramExtensionPoints (G := S.toGrp) (H := T.toGrp)
      (CommGroupScheme.groupHom c.hom)) e1.symm)))

omit [CharZero F] in
/-- An automorphism over `Ω` of a torus conjugate, by an inertia-fixed point, to a
torus split over the maximal unramified extension commutes with inertia. -/
theorem inertia_comm_of_conj {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsSplitTorus
      ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).obj S.toGrp))
    {G : GroupScheme (Spec (CommRingCat.of F))} {s : S.toGrp ⟶ G} {t : T.toGrp ⟶ G}
    {g : G.affinePoints 𝔸} {c : (𝕋).obj S ≅ (𝕋).obj T}
    (hc : GeometricLie.ConjugatesTori Ω s t g c) (ht : IsClosedSubgroup t)
    (hg : ∀ τ : separableInertia F, τ.val • g = g) (w : (𝕋).obj T ≅ (𝕋).obj T)
    (τ : separableInertia F) (y : affinePoints T.toGrp 𝔸) :
    isoPoints w (τ.val • y) = τ.val • isoPoints w y := by
  have hsymm : (isoPoints c).symm (τ.val • y) = τ.val • (isoPoints c).symm y := by
    apply (isoPoints c).injective
    rw [isoPoints_galois hc ht τ.val (hg τ), MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
  rw [isoPoints_conj c w, isoPoints_conj c w, hsymm,
    inertia_comm_endo hS (c.hom ≫ w.hom ≫ c.inv) τ, isoPoints_galois hc ht τ.val (hg τ)]

/-- The geometric Weyl action on `T` commutes with inertia. -/
theorem inertia_w (A : DiagramWeylMove Q) (τ : separableInertia F)
    (y : affinePoints D.T.toGrp 𝔸) :
    isoPoints A.w (τ.val • y) = τ.val • isoPoints A.w y :=
  inertia_comm_of_conj Q.pair.unrS Q.pair.conjG D.maxT.2.1
    (fun τ => inertia_fixes_unramified D.redG D.M Q.pair.unitG τ) A.w τ y

/-- The geometric Weyl action on `U` commutes with inertia. -/
theorem inertia_w' (A : DiagramWeylMove Q) (τ : separableInertia F)
    (z : affinePoints D.U.toGrp 𝔸) :
    isoPoints A.w' (τ.val • z) = τ.val • isoPoints A.w' z := by
  have hh := Q.pair.unitH
  rw [Q.pair.unramifiedH] at hh
  exact inertia_comm_of_conj Q.pair.unrB Q.pair.conjH D.maxU.2.1
    (fun τ => inertia_fixes_unramified D.redH D.N hh.1 τ) A.w' τ z

end Inertia

/-- All fields of `Compatible`, given the commutation of the Weyl action with
`α` and the inertia equivariance of both Weyl actions. -/
theorem compatible_of (A : DiagramWeylMove Q)
    (hcomm : ∀ y, isoPoints A.w (affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 y) =
      affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 (isoPoints A.w y))
    (hτ : ∀ τ : separableInertia F, ∀ y, isoPoints A.w (τ.val • y) = τ.val • isoPoints A.w y)
    (hτ' : ∀ τ : separableInertia F, ∀ z,
      isoPoints A.w' (τ.val • z) = τ.val • isoPoints A.w' z)
    (hint : (𝔹).map Q.pair.β.asIso.hom ≫ CommGroupScheme.groupHom A.source.hom =
      CommGroupScheme.groupHom A.source.hom ≫ (𝔹).map D.α.asIso.hom) :
    A.Compatible := by
  obtain ⟨x₀, hR₀, hc⟩ := A.fixed
  obtain ⟨m, hm⟩ := A.endoscopic
  have hq' := projection_apply A
  have hW : isoPoints A.w ∈ diagramFixedWeyl (affinePointsTarget D.R.toGrp D.r 𝔸).range
      (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸) (affinePointsTarget D.T.toGrp D.t 𝔸) :=
    ⟨x₀, hR₀, fun y => by rw [MulAut.conj_apply]; exact conjugatesTori_apply hc y⟩
  have hW' : ∀ z, affinePointsTarget D.U.toGrp D.u 𝔸 (isoPoints A.w' z) =
      m * affinePointsTarget D.U.toGrp D.u 𝔸 z * m⁻¹ := fun z => conjugatesTori_apply hm z
  have htinj := UnramifiedTwistAlignment.injective D.t D.maxT.2.1
  have huinj := UnramifiedTwistAlignment.injective D.u D.maxU.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, hint⟩
  · exact quotient_of hq' D.quotient hcomm
  · intro τ x
    exact inertia_of hq' (D.inertia τ) (hτ τ) (hτ' τ) x
  · exact weyl_of hq' D.weyl (smul_mem_range_iff D.r)
      (UnramifiedTwistAlignment.equivariant _) (UnramifiedTwistAlignment.equivariant _)
      (UnramifiedTwistAlignment.equivariant _) huinj hW hW'
  · intro σ
    exact cocycle_of hq' htinj huinj (fun y => conjugatesTori_apply hc y) hW'
      (Z.center σ) (Z.centerH σ)
  · have e1 : (CommGroupScheme.groupHom A.w.hom ≫ CommGroupScheme.groupHom A.w.inv :
        baseChanged F Ω D.T.toGrp ⟶ baseChanged F Ω D.T.toGrp) = 𝟙 _ :=
      congrArg CommGroupScheme.groupHom A.w.hom_inv_id
    have e2 : (CommGroupScheme.groupHom A.w'.inv ≫ CommGroupScheme.groupHom A.w'.hom :
        baseChanged F Ω D.U.toGrp ⟶ baseChanged F Ω D.U.toGrp) = 𝟙 _ :=
      congrArg CommGroupScheme.groupHom A.w'.inv_hom_id
    rw [Q.pair.compare]
    exact comp_cancel _ _ _ _ _ _ _ e1 e2

/-- The rational locus only sees the cocycle through its endoscopic image. -/
theorem rationalH_iff {A : DiagramWeylMove Q} (P : A.Compatible)
    (x : D.H.affinePoints 𝔸) : P.central.RationalH x ↔ Z.RationalH x := by
  change (∀ σ : Ω ≃ₐ[F] Ω, σ • x = affinePointsTarget D.U.toGrp D.u 𝔸
      (diagramExtensionPoints A.projection (Z.z.val σ)) * x) ↔ _
  simp only [P.cocycle]
  rfl

end Points

end DiagramWeylQuotient

open DiagramWeylQuotient in
/-- A Weyl change of an unramified diagram is compatible with it, and the
rational locus of the changed cocycle agrees with that of the original one. -/
theorem diagramWeylQuotient : DiagramWeylQuotientStatement.{u, v} := by
  intro F _ _ _ _ _ D Z X B O ε Q A
  exact ⟨compatible_of A (w_comm_alpha_points A) (inertia_w A) (inertia_w' A) (intertwine A),
    fun P x => rationalH_iff P x⟩

end Langlands.Endoscopy.Weighted
