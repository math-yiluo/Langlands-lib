import Langlands.Cohomology.ShapiroExplicit
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! # Evaluation in group cohomology on a finite family of orbits -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Cohomology

open CategoryTheory CategoryTheory.Limits MulAction groupCohomology Langlands.Shapiro

variable {k G S V : Type} [Field k] [Group G] [MulAction G S]
  [AddCommGroup V] [Module k V]

/-- Linear transport in a constant family of vector spaces over a `G`-set.
The map indexed by `g` and `s` transports the fiber at `s` to the fiber at `g • s`. -/
structure OrbitLinearTransport (k G S V : Type) [Field k] [Group G] [MulAction G S]
    [AddCommGroup V] [Module k V] where
  map : G → S → V →ₗ[k] V
  map_one (s : S) : map 1 s = LinearMap.id
  map_mul (g h : G) (s : S) : map (g * h) s = map g (h • s) ∘ₗ map h s

namespace OrbitLinearTransport

variable (t : OrbitLinearTransport k G S V)

/-- The transport obtained from an action on the common fiber. -/
def constant (ρ : Representation k G V) : OrbitLinearTransport k G S V where
  map g _ := ρ g
  map_one _ := ρ.map_one
  map_mul g h _ := ρ.map_mul g h

/-- The representation on all sections of the family. -/
def sections : Rep k G :=
  Rep.of
    { toFun := fun g => LinearMap.pi fun s => t.map g (g⁻¹ • s) ∘ₗ LinearMap.proj (g⁻¹ • s)
      map_one' := by
        apply LinearMap.ext
        intro f
        funext s
        change t.map 1 ((1 : G)⁻¹ • s) (f ((1 : G)⁻¹ • s)) = f s
        simp only [inv_one, one_smul, t.map_one, LinearMap.id_apply]
      map_mul' g h := by
        apply LinearMap.ext
        intro f
        funext s
        change t.map (g * h) ((g * h)⁻¹ • s) (f ((g * h)⁻¹ • s)) =
          t.map g (g⁻¹ • s) (t.map h (h⁻¹ • (g⁻¹ • s)) (f (h⁻¹ • (g⁻¹ • s))))
        simp only [mul_inv_rev, mul_smul, t.map_mul, LinearMap.comp_apply, smul_inv_smul] }

theorem sections_apply (g : G) (f : t.sections) (s : S) :
    (t.sections.ρ g f : S → V) s = t.map g (g⁻¹ • s) (f (g⁻¹ • s)) := rfl

/-- The stabilizer representation on the fiber at `s`. -/
def fiber (s : S) : Rep k (stabilizer G s) :=
  Rep.of
    { toFun := fun g => t.map g s
      map_one' := t.map_one s
      map_mul' g h := by
        change t.map (g.val * h.val) s = t.map g.val s ∘ₗ t.map h.val s
        rw [t.map_mul, mem_stabilizer_iff.mp h.property] }

/-- A section gives a coinduced function by transporting its value at `g⁻¹ • s` to `s`. -/
def toCoind (s : S) :
    t.sections ⟶ Rep.coind (stabilizer G s).subtype (t.fiber s) := by
  let e : (S → V) →ₗ[k] (G → V) :=
    LinearMap.pi fun g => t.map g (g⁻¹ • s) ∘ₗ LinearMap.proj (g⁻¹ • s)
  refine Rep.ofHom ⟨e.codRestrict _ (fun f a g => ?_), fun h => ?_⟩
  · have ha : a.val⁻¹ • s = s := mem_stabilizer_iff.mp a⁻¹.property
    change t.map (a.val * g) ((a.val * g)⁻¹ • s) (f ((a.val * g)⁻¹ • s)) =
      t.map a.val s (t.map g (g⁻¹ • s) (f (g⁻¹ • s)))
    simp only [mul_inv_rev, mul_smul, ha, t.map_mul, smul_inv_smul, LinearMap.comp_apply]
  · apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    change t.map g (g⁻¹ • s) (t.map h (h⁻¹ • (g⁻¹ • s)) (f (h⁻¹ • (g⁻¹ • s)))) =
      t.map (g * h) ((g * h)⁻¹ • s) (f ((g * h)⁻¹ • s))
    simp only [mul_inv_rev, mul_smul, t.map_mul, smul_inv_smul, LinearMap.comp_apply]

theorem toCoind_apply (s : S) (f : t.sections) (g : G) :
    ((t.toCoind s).hom f).val g = t.map g (g⁻¹ • s) (f (g⁻¹ • s)) := rfl

/-- Evaluation at `s` intertwines the action of its stabilizer. -/
def eval (s : S) :
    Rep.res (stabilizer G s).subtype t.sections ⟶ t.fiber s :=
  (Rep.resFunctor (stabilizer G s).subtype).map (t.toCoind s) ≫ coindEval _ _

@[simp]
theorem eval_apply (s : S) (f : t.sections) : (t.eval s).hom f = f s := by
  change t.map 1 ((1 : G)⁻¹ • s) (f ((1 : G)⁻¹ • s)) = f s
  simp only [inv_one, one_smul, t.map_one, LinearMap.id_apply]

/-- The map on cohomology given by restriction to a stabilizer and evaluation. -/
abbrev cohomologyEval (s : S) (q : ℕ) :
    groupCohomology t.sections q ⟶ groupCohomology (t.fiber s) q :=
  groupCohomology.map (stabilizer G s).subtype (t.eval s) q

private theorem cohomologyEval_eq (s : S) (q : ℕ) :
    t.cohomologyEval s q =
      (groupCohomology.functor k G q).map (t.toCoind s) ≫ shapiroMap _ _ q := by
  simp only [groupCohomology.functor_map, groupCohomology.map,
    ← HomologicalComplex.homologyMap_comp]
  congr 1

end OrbitLinearTransport

private def repProduct {J : Type} (A : J → Rep k G) : Rep k G :=
  Rep.of
    { toFun := fun g => LinearMap.pi fun j => (A j).ρ g ∘ₗ LinearMap.proj j
      map_one' := by ext f j; simp
      map_mul' := by intro g h; ext f j; simp [Module.End.mul_apply] }

private def repProductProj {J : Type} (A : J → Rep k G) (j : J) : repProduct A ⟶ A j :=
  Rep.ofHom ⟨LinearMap.proj j, fun _ => rfl⟩

private def repProductLift {J : Type} {A : J → Rep k G} {X : Rep k G}
    (f : ∀ j, X ⟶ A j) : X ⟶ repProduct A :=
  Rep.ofHom ⟨LinearMap.pi fun j => (f j).hom.toLinearMap, fun g => by
    apply LinearMap.ext
    intro x
    funext j
    exact Rep.hom_comm_apply (f j) g x⟩

private def repProductIsLimit {J : Type} (A : J → Rep k G) :
    IsLimit (Fan.mk (repProduct A) (repProductProj A)) :=
  Fan.IsLimit.mk _ (fun s => repProductLift s.proj) (fun _ _ => rfl) fun _ f hf => by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    funext j
    exact congrArg (fun m => m.hom x) (hf j)

private theorem groupCohomologyRepProduct_bijective {J : Type} [Finite J]
    (A : J → Rep k G) (q : ℕ) :
    Function.Bijective (LinearMap.pi fun j =>
      ((groupCohomology.functor k G q).map (repProductProj A j)).hom) := by
  let H := groupCohomology.functor k G q
  let : H.Additive := by
    change (cochainsFunctor k G ⋙
      HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q).Additive
    infer_instance
  let h := isLimitFanMkObjOfIsLimit H A (repProductProj A) (repProductIsLimit A)
  let e := h.conePointUniqueUpToIso (ModuleCat.productConeIsLimit (fun j => H.obj (A j)))
  exact ConcreteCategory.bijective_of_isIso e.hom

namespace OrbitLinearTransport

variable (t : OrbitLinearTransport k G S V)
variable {J : Type} (a : J → S)

private theorem toCoindLift_bijective
    (hcover : ∀ s, ∃ (j : J) (g : G), g • a j = s)
    (hsep : ∀ i j (g : G), g • a i = a j → i = j) :
    Function.Bijective (repProductLift (fun j => t.toCoind (a j))).hom := by
  classical
  constructor
  · intro f f' he
    funext s
    obtain ⟨j, g, rfl⟩ := hcover s
    have ha := congrArg (fun c => (c j).val g⁻¹) he
    change t.map g⁻¹ (g⁻¹⁻¹ • a j) (f (g⁻¹⁻¹ • a j)) =
      t.map g⁻¹ (g⁻¹⁻¹ • a j) (f' (g⁻¹⁻¹ • a j)) at ha
    rw [inv_inv] at ha
    have hb := congrArg (t.map g (a j)) ha
    have hmap : t.map g (a j) ∘ₗ t.map g⁻¹ (g • a j) = LinearMap.id := by
      simpa only [inv_smul_smul, mul_inv_cancel, t.map_one] using
        (t.map_mul g g⁻¹ (g • a j)).symm
    simpa only [← LinearMap.comp_apply, hmap, LinearMap.id_apply] using hb
  · intro c
    choose j g hs using hcover
    let f : t.sections := fun s => t.map (g s) (a (j s)) ((c (j s)).val (g s)⁻¹)
    refine ⟨f, ?_⟩
    funext i
    apply Subtype.ext
    funext x
    let s := x⁻¹ • a i
    have hx : (x * g s) • a (j s) = a i := by
      rw [mul_smul, hs s]
      exact smul_inv_smul x (a i)
    have hji : j s = i := hsep _ _ _ hx
    have hfix : x * g s ∈ stabilizer G (a i) := mem_stabilizer_iff.mpr (hji ▸ hx)
    let y : stabilizer G (a i) := ⟨x * g s, hfix⟩
    have hc := (c i).property y (g s)⁻¹
    change (c i).val ((x * g s) * (g s)⁻¹) =
      t.map (x * g s) (a i) ((c i).val (g s)⁻¹) at hc
    change t.map x s (t.map (g s) (a (j s)) ((c (j s)).val (g s)⁻¹)) = (c i).val x
    have hmap := LinearMap.congr_fun (t.map_mul x (g s) (a (j s)))
      ((c (j s)).val (g s)⁻¹)
    rw [LinearMap.comp_apply, hs s] at hmap
    rw [← hmap]
    rw [mul_inv_cancel_right] at hc
    rw [hji]
    exact hc.symm

/-- Restriction and evaluation on one representative of each orbit jointly give an
isomorphism on group cohomology when there are finitely many orbits. -/
theorem cohomologyEval_pi_bijective [Finite J]
    (hcover : ∀ s, ∃ (j : J) (g : G), g • a j = s)
    (hsep : ∀ i j (g : G), g • a i = a j → i = j) (q : ℕ) :
    Function.Bijective (LinearMap.pi fun j => (t.cohomologyEval (a j) q).hom) := by
  let A (j : J) := Rep.coind (stabilizer G (a j)).subtype (t.fiber (a j))
  let F := repProductLift (fun j => t.toCoind (a j))
  let H := groupCohomology.functor k G q
  have : IsIso F := (ConcreteCategory.isIso_iff_bijective F).mpr (t.toCoindLift_bijective a hcover hsep)
  have hF : Function.Bijective (H.map F) := ConcreteCategory.bijective_of_isIso (H.map F)
  have he : Function.Bijective (fun (x : ∀ j, groupCohomology (A j) q) j =>
      shapiroMap (stabilizer G (a j)) (t.fiber (a j)) q (x j)) :=
    Function.Bijective.piMap fun j => ConcreteCategory.bijective_of_isIso
      (shapiroIso (stabilizer G (a j)) (t.fiber (a j)) q).hom
  have h := he.comp ((groupCohomologyRepProduct_bijective A q).comp hF)
  have hEq : (fun (x : groupCohomology t.sections q) j => t.cohomologyEval (a j) q x) =
      (fun x j => (H.map F ≫ H.map (repProductProj A j) ≫ shapiroMap _ _ q) x) := by
    funext x j
    rw [t.cohomologyEval_eq, ← Category.assoc, ← H.map_comp]
    rfl
  change Function.Bijective (fun (x : groupCohomology t.sections q) j =>
    t.cohomologyEval (a j) q x)
  rw [hEq]
  exact h

end OrbitLinearTransport

end Langlands.Cohomology
