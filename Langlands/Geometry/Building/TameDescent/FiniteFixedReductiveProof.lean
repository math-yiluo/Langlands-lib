import Langlands.Geometry.Building.TameDescent.FiniteFixedReductiveStatement
import Langlands.GroupScheme.ConstantFinite
import Langlands.GroupScheme.Torus.CocycleConjugacyLifting
import Langlands.GroupScheme.CorepresentedSmooth
import Langlands.AlgebraicGeometry.AffineLiftingSmooth
import Langlands.GroupScheme.AutomorphicAction.AffineFiniteTypeCocycleModelProof
import Langlands.GroupScheme.AutomorphicAction.AffineCocycleQuotient
import Langlands.GroupScheme.SmoothActionAffineOrbitProof
import Langlands.GroupScheme.Reductive.AffineHomogeneousQuotientProof

/-! # Reductive neutral components of fixed groups of finite actions of invertible order: proof

A finite group `Θ` acting on `H` through `θ : Θ →* Aut H` gives an action of the constant
group scheme `Θ` on `H` whose fixed subgroup functor is `H^Θ`. Following the proof of
Conrad–Gabber–Prasad, Proposition A.8.12, an affine finite-type cocycle model `M` of this action
has a smooth action relation `(g, x) ↦ (g · x, x)`: conjugacies between cocycles lift through
square-zero thickenings, because the twisted action of `Θ` on the base-changed coordinate
algebra of `H` has invariant lifts by averaging (the order of `Θ` is invertible). The orbit of
the base point of `M` is then an affine homogeneous quotient of `H` by `H^Θ`, and a smooth
closed subgroup with an affine homogeneous quotient of a connected reductive group has
connected reductive identity component. Smoothness of `H^Θ` is the Library theorem
`smooth_of_isFixedPointRepresentation`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Geometry.Building.FiniteFixedReductive

open Langlands.GroupScheme

section Action

variable {S : Scheme.{u}} {Θ : Type u} [Group Θ] [Finite Θ] {H : GroupScheme S}

/-- The automorphism of the underlying scheme of `H` by which `t` acts. -/
abbrev autHom (θ : Θ →* Aut H) (t : Θ) : H.X ⟶ H.X := (θ t).asIso.hom.hom.hom

omit [Finite Θ] in
theorem autHom_mul (θ : Θ →* Aut H) (s t : Θ) :
    autHom θ (s * t) = autHom θ t ≫ autHom θ s := by
  simp only [autHom, map_mul, Aut.mul_asIso, Iso.trans_hom, Grp.comp_hom_hom]

omit [Finite Θ] in
theorem autHom_one (θ : Θ →* Aut H) : autHom θ 1 = 𝟙 H.X := by
  simp only [autHom, map_one, Aut.one_asIso, Iso.refl_hom]
  rfl

theorem lift_whiskerLeft_extend {T : Over S} (h : T ⟶ ConstantFinite.space S Θ)
    (x : T ⟶ H.X) (θ : Θ →* Aut H) :
    lift h x ≫ ConstantFinite.extend (autHom θ) =
      lift h (𝟙 T) ≫ (ConstantFinite.space S Θ ◁ x) ≫ ConstantFinite.extend (autHom θ) := by
  rw [lift_whiskerLeft_assoc, Category.id_comp]

theorem component_whiskerLeft_extend {T : Over S} (t : Θ) (x : T ⟶ H.X) (θ : Θ →* Aut H) :
    lift (ConstantFinite.point T t) (𝟙 T) ≫ (ConstantFinite.space S Θ ◁ x) ≫
      ConstantFinite.extend (autHom θ) = x ≫ autHom θ t := by
  rw [lift_whiskerLeft_assoc, Category.id_comp, ConstantFinite.lift_point_extend]

/-- The action of the constant group scheme `Θ` on `H` through `θ`. -/
def constantAction (θ : Θ →* Aut H) : AutomorphicAction (ConstantFinite.group S Θ) H where
  hom := ConstantFinite.extend (autHom θ)
  one_left {T} g := by
    rw [← ConstantFinite.point_one, ConstantFinite.lift_point_extend, autHom_one,
      Category.comp_id]
  mul_left {T} h h' g := by
    have key := ConstantFinite.extend_assoc (S := S) (Y := H.X) (autHom θ)
      (fun s t => autHom_mul θ s t)
    have e := congrArg (fun f => lift (lift h h') g ≫ f) key
    simp only [lift_whiskerRight_assoc, lift_lift_associator_hom_assoc,
      lift_whiskerLeft_assoc] at e
    rw [Hom.mul_def]
    exact e
  mul_right {T} h g g' := by
    have key : (ConstantFinite.space S Θ ◁ (g * g')) ≫ ConstantFinite.extend (autHom θ) =
        ((ConstantFinite.space S Θ ◁ g) ≫ ConstantFinite.extend (autHom θ)) *
          ((ConstantFinite.space S Θ ◁ g') ≫ ConstantFinite.extend (autHom θ)) := by
      apply ConstantFinite.component_ext
      intro t
      rw [component_whiskerLeft_extend, MonObj.comp_mul, component_whiskerLeft_extend,
        component_whiskerLeft_extend, MonObj.mul_comp]
    rw [lift_whiskerLeft_extend, key, MonObj.comp_mul, ← lift_whiskerLeft_extend,
      ← lift_whiskerLeft_extend]

@[simp] theorem constantAction_act_point (θ : Θ →* Aut H) {T : Over S} (t : Θ)
    (g : T ⟶ H.X) :
    (constantAction θ).act (ConstantFinite.point T t) g = g ≫ autHom θ t :=
  ConstantFinite.lift_point_extend _ _ _

/-- A point is fixed by the constant action exactly when every `θ t` fixes it. -/
theorem constantAction_isFixed_iff (θ : Θ →* Aut H) {T : Over S} (g : T ⟶ H.X) :
    (constantAction θ).IsFixed g ↔ ∀ t : Θ, g ≫ autHom θ t = g := by
  constructor
  · intro hg t
    have e := hg T (𝟙 T) (ConstantFinite.point T t)
    rwa [Category.id_comp, constantAction_act_point] at e
  · intro hg T' b h
    have key : (ConstantFinite.space S Θ ◁ (b ≫ g)) ≫ ConstantFinite.extend (autHom θ) =
        snd (ConstantFinite.space S Θ) T' ≫ b ≫ g := by
      apply ConstantFinite.component_ext
      intro t
      rw [component_whiskerLeft_extend, Category.assoc, hg t, lift_snd_assoc, Category.id_comp]
    change lift h (b ≫ g) ≫ ConstantFinite.extend (autHom θ) = b ≫ g
    rw [lift_whiskerLeft_extend, key, lift_snd_assoc, Category.id_comp]

/-- A fixed-point representation of `θ` represents the fixed subgroup of the constant
action. -/
theorem constantAction_isRepresentedBy (θ : Θ →* Aut H) {C : GroupScheme S} {c : C ⟶ H}
    (hc : IsFixedPointRepresentation θ c) :
    (constantAction θ).fixedSubgroup.IsRepresentedBy c := by
  refine ⟨hc.1, ?_⟩
  ext T p
  exact SubgroupFunctor.mem_range.trans ((hc.2 T p).trans (constantAction_isFixed_iff θ p).symm)

end Action

/-- **Invariant lifts by averaging.** Let a finite group `Θ` of order invertible in `R` act on
a formally smooth `R`-algebra `A` through `σ`, and let `I` be a square-zero ideal of `B`. A
`Θ`-invariant homomorphism `A → B ⧸ I` lifts to a `Θ`-invariant homomorphism `A → B`: average
the translates of any lift. (The same argument appears as a private lemma in
`Langlands.Geometry.Building.TameDescent.CyclicFixedSmooth`.) -/
private theorem exists_invariant_lift {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra.FormallySmooth R A] {Θ : Type u} [Group Θ] [Fintype Θ]
    (hn : IsUnit (Fintype.card Θ : R)) (σ : Θ → A →ₐ[R] A)
    (hσ : ∀ s t x, σ t (σ s x) = σ (s * t) x) (I : Ideal B) (hI : I ^ 2 = ⊥)
    (f : A →ₐ[R] B ⧸ I) (hf : ∀ t x, f (σ t x) = f x) :
    ∃ k : A →ₐ[R] B, (Ideal.Quotient.mkₐ R I).comp k = f ∧
      ∀ t x, k (σ t x) = k x := by
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.comp_surjective R A I hI f
  have hg' (x : A) : (Ideal.Quotient.mkₐ R I) (g x) = f x := DFunLike.congr_fun hg x
  let n : Bˣ := Units.map (algebraMap R B).toMonoidHom hn.unit
  have hnB : (n : B) = (Fintype.card Θ : B) := by
    change algebraMap R B (hn.unit : R) = _
    rw [hn.unit_spec, map_natCast]
  let invN : B := ↑n⁻¹
  have hinvN : invN * (Fintype.card Θ : B) = 1 := by
    rw [← hnB]
    exact n.inv_mul
  have hscale (v : B) : invN * (Fintype.card Θ • v) = v := by
    rw [nsmul_eq_mul, ← mul_assoc, hinvN, one_mul]
  let δ (t : Θ) (x : A) := g (σ t x) - g x
  have hδ (t : Θ) (x : A) : δ t x ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk R]
    change (Ideal.Quotient.mkₐ R I) (g (σ t x) - g x) = 0
    rw [map_sub, hg', hg', hf, sub_self]
  have hmul {x y : B} (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 := by
    have h : x * y ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul hx hy
    rw [hI] at h
    exact h
  have hδmul (t : Θ) (x y : A) : δ t (x * y) = g x * δ t y + δ t x * g y := by
    have h := hmul (hδ t x) (hδ t y)
    dsimp [δ] at h ⊢
    rw [map_mul, map_mul, map_mul]
    linear_combination h
  let d (x : A) := invN * ∑ t : Θ, δ t x
  have hd (x : A) : d x ∈ I :=
    I.mul_mem_left _ (I.sum_mem fun t _ => hδ t x)
  let k : A →ₐ[R] B :=
    { toFun := fun x => g x + d x
      map_one' := by simp [d, δ]
      map_zero' := by simp [d, δ]
      map_add' := by
        intro x y
        have hδadd (t : Θ) : δ t (x + y) = δ t x + δ t y := by
          simp only [δ, map_add]
          ring
        simp only [d, hδadd, Finset.sum_add_distrib, mul_add, map_add]
        ring
      map_mul' := by
        intro x y
        have h : d x * d y = 0 := hmul (hd x) (hd y)
        simp only [map_mul, add_mul, mul_add, h, add_zero]
        have hdmul : d (x * y) = g x * d y + d x * g y := by
          simp only [d, hδmul, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul, mul_assoc, mul_add]
          ring
        rw [hdmul]
        ring
      commutes' := by
        intro r
        simp [d, δ] }
  have hk (x : A) : k x = invN * ∑ t : Θ, g (σ t x) := by
    change g x + invN * ∑ t : Θ, (g (σ t x) - g x) = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, mul_sub, hscale]
    ring
  refine ⟨k, ?_, ?_⟩
  · apply AlgHom.ext
    intro x
    change (Ideal.Quotient.mkₐ R I) (g x + d x) = f x
    rw [map_add, ← AlgHom.comp_apply, hg, Ideal.Quotient.mkₐ_eq_mk R,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hd x), add_zero]
  · intro s x
    simp only [hk, hσ]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft s) (fun t => g (σ t x))

section Twisted

variable {S : Scheme.{u}} {H G : GroupScheme S} (a : AutomorphicAction H G)
  {T : Over S} (cx cy : a.Cocycle T)

/-- The twisted action `h · g = cy(h) a_h(g) cx(h)⁻¹` on points over a test `b : V ⟶ T`. -/
def twistedPoint {V : Over S} (b : V ⟶ T) (h : V ⟶ H.X) (g : V ⟶ G.X) : V ⟶ G.X :=
  AutomorphicAction.Cocycle.eval cy b h * a.act h g *
    (AutomorphicAction.Cocycle.eval cx b h)⁻¹

theorem twistedPoint_naturality {V V' : Over S} (v : V' ⟶ V) (b : V ⟶ T)
    (h : V ⟶ H.X) (g : V ⟶ G.X) :
    v ≫ twistedPoint a cx cy b h g = twistedPoint a cx cy (v ≫ b) (v ≫ h) (v ≫ g) := by
  simp only [twistedPoint, MonObj.comp_mul, GrpObj.comp_inv,
    AutomorphicAction.Cocycle.eval_naturality, a.naturality]

private theorem mul_mul_inv_eq_iff {Γ : Type*} [Group Γ] (y z x g : Γ) :
    y * z * x⁻¹ = g ↔ g * x * z⁻¹ = y := by
  constructor
  · rintro rfl
    group
  · rintro rfl
    group

/-- The fixed equation of the twisted action is the evaluated conjugacy equation. -/
theorem twistedPoint_eq_iff {V : Over S} (b : V ⟶ T) (h : V ⟶ H.X) (g : T ⟶ G.X) :
    twistedPoint a cx cy b h (b ≫ g) = b ≫ g ↔
      (AutomorphicAction.Cocycle.conjugate g cx).eval b h = cy.eval b h := by
  rw [AutomorphicAction.Cocycle.eval_conjugate, a.act_inv, twistedPoint]
  exact mul_mul_inv_eq_iff _ _ _ _

theorem twistedPoint_restrict {T' V : Over S} (b' : T' ⟶ T) (b : V ⟶ T')
    (h : V ⟶ H.X) (g : V ⟶ G.X) :
    twistedPoint a (AutomorphicAction.Cocycle.restrict b' cx)
      (AutomorphicAction.Cocycle.restrict b' cy) b h g = twistedPoint a cx cy (b ≫ b') h g := by
  simp only [twistedPoint, AutomorphicAction.Cocycle.eval_restrict]

theorem twistedPoint_mul {V : Over S} (b : V ⟶ T) (h h' : V ⟶ H.X) (g : V ⟶ G.X) :
    twistedPoint a cx cy b (h * h') g =
      twistedPoint a cx cy b h (twistedPoint a cx cy b h' g) := by
  simp only [twistedPoint, AutomorphicAction.Cocycle.eval_mul, a.act_mul_left,
    a.act_mul_right, a.act_inv]
  group

end Twisted

/-- Cocycles for the constant group scheme `Θ` agree once they agree at every label. -/
theorem cocycle_ext_constant {S : Scheme.{u}} {Θ : Type u} [Group Θ] [Finite Θ]
    {G : GroupScheme S} {a : AutomorphicAction (ConstantFinite.group S Θ) G} {T : Over S}
    {c d : a.Cocycle T}
    (h : ∀ t : Θ, c.eval (𝟙 T) (ConstantFinite.point T t) =
      d.eval (𝟙 T) (ConstantFinite.point T t)) :
    c = d := by
  apply AutomorphicAction.Cocycle.ext
  rw [← cancel_epi (β_ (ConstantFinite.space S Θ) T).hom]
  apply ConstantFinite.component_ext
  intro t
  simpa only [lift_braiding_hom_assoc, AutomorphicAction.Cocycle.eval] using h t

section Coordinates

open Langlands.GroupScheme.CharacterAction (baseRing baseChange restrictScalars
  restrictScalarsMap toRestrict restrictIso coordinatePoint ofCoordinatePoint
  coordinatePoint_ofCoordinatePoint coordinatePoint_injective coordinatePoint_comp
  structurePoint map_structurePoint)

variable {R : CommRingCat.{u}} {Θ : Type u} [Group Θ] [Finite Θ]
  {G : GroupScheme (Spec R)} [IsAffine G.X.left]
  (a : AutomorphicAction (ConstantFinite.group (Spec R) Θ) G) {C : CommAlgCat.{u} R}
  (cx cy : a.Cocycle ((algSpec R).obj (op C)))

/-- The automorphism of the base change `C ⊗[R] A` of the coordinate algebra `A` of `G`
through which `t` acts on points by the twisted action. -/
def sigma (t : Θ) :
    baseChange C (AffineCoordinates.algebra G) ⟶ baseChange C (AffineCoordinates.algebra G) :=
  ofCoordinatePoint (twistedPoint a cx cy (structurePoint _)
    (ConstantFinite.point _ t) (coordinatePoint (𝟙 _)))

theorem coordinatePoint_sigma_comp (t : Θ) {D : CommAlgCat.{u} (baseRing C)}
    (p : baseChange C (AffineCoordinates.algebra G) ⟶ D) :
    coordinatePoint (sigma a cx cy t ≫ p) =
      twistedPoint a cx cy (structurePoint D) (ConstantFinite.point _ t)
        (coordinatePoint p) := by
  rw [coordinatePoint_comp, sigma, coordinatePoint_ofCoordinatePoint, twistedPoint_naturality,
    map_structurePoint, ConstantFinite.comp_point, ← coordinatePoint_comp, Category.id_comp]

theorem sigma_mul (s t : Θ) :
    sigma a cx cy s ≫ sigma a cx cy t = sigma a cx cy (s * t) := by
  apply coordinatePoint_injective
  rw [coordinatePoint_sigma_comp]
  simp only [sigma, coordinatePoint_ofCoordinatePoint]
  rw [← twistedPoint_mul, ConstantFinite.point_mul]

/-- **Lifting conjugacies through square-zero thickenings.** Let the coordinate algebra of
`G` be formally smooth over `R`, let the order of `Θ` be a unit in `R`, and let `I` be a
square-zero ideal of `C`. A point `g₀` over `C ⧸ I` conjugating the restriction of `cx` to that
of `cy` lifts to a point over `C` conjugating `cx` to `cy`. -/
theorem exists_conjugate_lift [Fintype Θ]
    [Algebra.FormallySmooth R (AffineCoordinates.algebra G)]
    (hn : IsUnit (Fintype.card Θ : R)) (I : Ideal C) (hI : I ^ 2 = ⊥)
    (g₀ : (algSpec R).obj (op (CommAlgCat.of R (C ⧸ I))) ⟶ G.X)
    (hg₀ : AutomorphicAction.Cocycle.conjugate g₀
        (AutomorphicAction.Cocycle.restrict
          ((algSpec R).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R I)).op) cx) =
      AutomorphicAction.Cocycle.restrict
        ((algSpec R).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R I)).op) cy) :
    ∃ g : (algSpec R).obj (op C) ⟶ G.X,
      (algSpec R).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R I)).op ≫ g = g₀ ∧
        AutomorphicAction.Cocycle.conjugate g cx = cy := by
  let π := (algSpec R).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ R I)).op
  let A' : CommAlgCat.{u} (baseRing C) := CommAlgCat.of (baseRing C) (C ⧸ I)
  let C' : CommAlgCat.{u} (baseRing C) := CommAlgCat.of (baseRing C) C
  let isoA : restrictScalars C A' ≅ CommAlgCat.of R (C ⧸ I) :=
    restrictIso (C := C) (CommAlgCat.of R (C ⧸ I))
  let isoC : restrictScalars C C' ≅ C := restrictIso (C := C) C
  let x₀ : baseChange C (AffineCoordinates.algebra G) ⟶ A' :=
    ofCoordinatePoint ((algSpec R).map isoA.inv.op ≫ g₀)
  have hx₀ (t : Θ) : sigma a cx cy t ≫ x₀ = x₀ := by
    apply coordinatePoint_injective
    have hred : CommAlgCat.ofHom (Ideal.Quotient.mkₐ R I) ≫ isoA.inv = toRestrict A' := by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro c
      rfl
    let β := (algSpec R).map isoA.inv.op
    have hβ : β ≫ π = structurePoint A' := by
      rw [structurePoint, ← hred]
      simp only [β, π, op_comp, Functor.map_comp]
    have hfix := (twistedPoint_eq_iff a _ _ β (ConstantFinite.point _ t) g₀).2
      (by rw [hg₀])
    rw [twistedPoint_restrict, hβ] at hfix
    rw [coordinatePoint_sigma_comp, coordinatePoint_ofCoordinatePoint]
    exact hfix
  have hnC : IsUnit (Fintype.card Θ : baseRing C) := by
    simpa using hn.map (algebraMap R C)
  obtain ⟨k, hk, hkfix⟩ := exists_invariant_lift (R := baseRing C)
    (A := baseChange C (AffineCoordinates.algebra G)) (B := C') hnC
    (fun t => (sigma a cx cy t).hom)
    (fun s t x => by
      change (sigma a cx cy s ≫ sigma a cx cy t).hom x = _
      rw [sigma_mul])
    I hI x₀.hom
    (fun t x => by
      change (sigma a cx cy t ≫ x₀).hom x = _
      rw [hx₀])
  let y : baseChange C (AffineCoordinates.algebra G) ⟶ C' := CommAlgCat.ofHom k
  have hyred : y ≫ (CommAlgCat.ofHom (Ideal.Quotient.mkₐ (baseRing C) I) : C' ⟶ A') = x₀ :=
    CommAlgCat.hom_ext hk
  have hyfix (t : Θ) : sigma a cx cy t ≫ y = y :=
    CommAlgCat.hom_ext (AlgHom.ext (hkfix t))
  refine ⟨(algSpec R).map isoC.hom.op ≫ coordinatePoint y, ?_, ?_⟩
  · have h₁ : isoC.hom ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ R I) =
        restrictScalarsMap (CommAlgCat.ofHom (Ideal.Quotient.mkₐ (baseRing C) I)) ≫
          isoA.hom := by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro c
      rfl
    rw [← Category.assoc, ← Functor.map_comp, ← op_comp, h₁, op_comp, Functor.map_comp,
      Category.assoc, ← coordinatePoint_comp, hyred, coordinatePoint_ofCoordinatePoint,
      ← Category.assoc, ← Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · apply cocycle_ext_constant
    intro t
    rw [← twistedPoint_eq_iff, Category.id_comp]
    have h₂ := congrArg coordinatePoint (hyfix t)
    rw [coordinatePoint_sigma_comp] at h₂
    have h₃ := congrArg ((algSpec R).map isoC.hom.op ≫ ·) h₂
    rw [twistedPoint_naturality, ConstantFinite.comp_point] at h₃
    have e₁ : toRestrict C' ≫ isoC.hom = 𝟙 C := by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro c
      rfl
    have k₁ : (algSpec R).map isoC.hom.op ≫ structurePoint C' = 𝟙 _ := by
      rw [structurePoint, ← Functor.map_comp, ← op_comp, e₁, op_id,
        CategoryTheory.Functor.map_id]
    rw [k₁] at h₃
    exact h₃

end Coordinates

/-- **Smoothness of the action relation** (Conrad–Gabber–Prasad, proof of Proposition A.8.12,
for a finite constant acting group of invertible order). For an action of the constant group
scheme `Θ` on a smooth affine group over a field in which the order of `Θ` is invertible, the
map `(g, x) ↦ (g · x, x)` on any affine finite-type cocycle model is smooth. -/
theorem cocycleModelActionRelationSmooth (k : Type u) [Field k] (Θ : Type u) [Group Θ]
    [Fintype Θ] (hn : IsUnit (Fintype.card Θ : k))
    (G : GroupScheme (Spec (CommRingCat.of k))) [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (a : AutomorphicAction (ConstantFinite.group (Spec (CommRingCat.of k)) Θ) G)
    (M : a.CocycleModel) [IsAffineHom M.scheme.hom] [LocallyOfFiniteType M.scheme.hom] :
    Smooth M.actionRelation.left := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine M.scheme.left := isAffine_of_isAffineHom M.scheme.hom
  have : Algebra.Smooth (CommRingCat.of k) (AffineCoordinates.algebra G) :=
    AffineCoordinates.smooth_algebra G inferInstance
  have : IsAffine (G.X ⊗ M.scheme).left := by
    change IsAffine (CategoryTheory.Limits.pullback G.X.hom M.scheme.hom)
    infer_instance
  have : IsAffine (M.scheme ⊗ M.scheme).left := by
    change IsAffine (CategoryTheory.Limits.pullback M.scheme.hom M.scheme.hom)
    infer_instance
  have : LocallyOfFiniteType (G.X ⊗ M.scheme).hom := by
    change LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.fst G.X.hom M.scheme.hom ≫ G.X.hom)
    infer_instance
  have : IsLocallyNoetherian M.scheme.left := LocallyOfFiniteType.isLocallyNoetherian M.scheme.hom
  have : IsLocallyNoetherian (M.scheme ⊗ M.scheme).left := by
    change IsLocallyNoetherian (CategoryTheory.Limits.pullback M.scheme.hom M.scheme.hom)
    infer_instance
  have : LocallyOfFiniteType M.actionRelation.left := by
    have : LocallyOfFiniteType (M.actionRelation.left ≫ (M.scheme ⊗ M.scheme).hom) := by
      rw [Over.w]
      infer_instance
    exact locallyOfFiniteType_of_comp _ (M.scheme ⊗ M.scheme).hom
  apply AlgebraicGeometry.AffineLifting.smooth_of_lifting
  intro C I hI y x₀ hsq
  let π := (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (Ideal.Quotient.mkₐ _ I)).op
  let g₀ := x₀ ≫ fst G.X M.scheme
  let m₀ := x₀ ≫ snd G.X M.scheme
  let yy := y ≫ fst M.scheme M.scheme
  let xx := y ≫ snd M.scheme M.scheme
  have hx₀ : x₀ = CartesianMonoidalCategory.lift g₀ m₀ := by
    simp only [g₀, m₀]
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have hrel : ∀ {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ G.X) (m : T ⟶ M.scheme),
      CartesianMonoidalCategory.lift g m ≫ M.actionRelation =
        CartesianMonoidalCategory.lift (M.action.act g m) m := by
    intro T g m
    rw [AutomorphicAction.CocycleModel.actionRelation, comp_lift, lift_snd]
    rfl
  rw [hx₀, hrel] at hsq
  have hfst : M.action.act g₀ m₀ = π ≫ yy := by
    have := congrArg (· ≫ fst M.scheme M.scheme) hsq
    simpa [yy] using this
  have hsnd : m₀ = π ≫ xx := by
    have := congrArg (· ≫ snd M.scheme M.scheme) hsq
    simpa [xx] using this
  have hg₀ : AutomorphicAction.Cocycle.conjugate g₀
      (AutomorphicAction.Cocycle.restrict π (M.cocycle xx)) =
        AutomorphicAction.Cocycle.restrict π (M.cocycle yy) := by
    rw [M.restrict_cocycle, M.restrict_cocycle, ← hsnd, ← hfst, M.cocycle_act]
  obtain ⟨g, hgred, hg⟩ := exists_conjugate_lift a (M.cocycle xx) (M.cocycle yy)
    hn I hI g₀ hg₀
  have hact : M.action.act g xx = yy := by
    apply M.cocycle_injective
    rw [M.cocycle_act, hg]
  refine ⟨CartesianMonoidalCategory.lift g xx, ?_, ?_⟩
  · rw [hrel, hact]
    simp [yy, xx]
  · rw [comp_lift, hgred, ← hsnd, hx₀]

end Langlands.Geometry.Building.FiniteFixedReductive

namespace Langlands.Geometry.Building

open Langlands.GroupScheme FiniteFixedReductive

/-- **Fixed points of a finite group of invertible order** (Prasad–Yu 2002, Theorem 2.1;
Conrad–Gabber–Prasad, proof of Proposition A.8.12). Let `H` be a connected reductive group
over a field `k` and `Θ` a finite group, of order invertible in `k`, acting on `H` through `θ`.
Every closed subgroup `c : C ⟶ H` representing the fixed points `H^Θ` is smooth, and its
identity component is connected reductive. -/
theorem finiteFixedReductive : FiniteFixedReductiveStatement.{u} := by
  intro k _ H hH Θ _ _ hn θ C c hc hcl
  let := Fintype.ofFinite Θ
  have hn' : IsUnit (Fintype.card Θ : k) := by
    rw [← Nat.card_eq_fintype_card]
    exact hn.isUnit
  let : Smooth H.X.hom := hH.smooth
  let : IsAffineHom H.X.hom := hH.isAffineHom
  have hC : Smooth C.X.hom :=
    smooth_of_isFixedPointRepresentation (R := CommRingCat.of k) θ hn' c hc hcl
  refine ⟨hC, ?_⟩
  let : Smooth C.X.hom := hC
  let : IsClosedImmersion c.hom.hom.left := hcl
  let : IsAffineHom C.X.hom := by
    have h : IsAffineHom (c.hom.hom.left ≫ H.X.hom) := inferInstance
    simpa only [Over.w] using h
  let a := constantAction θ
  have hrep : a.fixedSubgroup.IsRepresentedBy c := constantAction_isRepresentedBy θ hc
  obtain ⟨M, hMaff, hMft⟩ :=
    AutomorphicAction.AffineFiniteTypeCocycleModelProof.affineFiniteTypeCocycleModel k
      (ConstantFinite.group (Spec (CommRingCat.of k)) Θ) H a
  let : IsAffineHom M.scheme.hom := hMaff
  let : LocallyOfFiniteType M.scheme.hom := hMft
  have hrel : Smooth M.actionRelation.left :=
    cocycleModelActionRelationSmooth k Θ hn' H a M
  obtain ⟨O, p, f, hOaff, _hOft, _hOqc, hfopen, _hfclosed, hp, hs, _hpqc, hf⟩ :=
    SchemeAction.smoothActionAffineOrbit k H M.scheme M.action hrel M.basepoint
  let : IsAffineHom O.hom := hOaff
  let : IsOpenImmersion f.left := hfopen
  let : Mono f := Over.mono_of_mono_left f
  have hf' : p ≫ f = M.orbit := hf
  exact affineHomogeneousQuotientReductive k H hH C c hcl hC
    (M.affineHomogeneousQuotientOfOrbit c hrep O p f hf' hp hs)
    (M.affineHomogeneousQuotientOfOrbit_isAffineHom c hrep O p f hf' hp hs)

end Langlands.Geometry.Building
