import Langlands.Correspondence.Laumon.KummerLevelImage
import Langlands.Correspondence.Laumon.OriginInertiaAction
import Langlands.Correspondence.Laumon.SpecialCoverCriterion
import Langlands.Correspondence.Laumon.LaurentKummerGaloisLift
import Langlands.Correspondence.Laumon.GmKummerModel

/-!
# Special covers from covers of the punctured end above a Kummer level

Let `k` be a finite field of characteristic `p`, `k'` a finite separable extension, `n ≥ 1` an
integer invertible in `k'`, `e` an end and `q = kummerConstantMap k k' n e : 𝔾_m,k' → 𝔾_m,k`.
The main theorem (`exists_specialCover_of_hasPGroupMonodromy_pullback`) is the essential
surjectivity half of Katz (1986), Main Theorem (1.4.1), p. 76, above such a level, in terms of
monodromy: for a finite étale cover `D` of the punctured end whose inverse image to
`Spec k'((u))` has `p`-group monodromy there is a special cover `E` of `𝔾_m,k` such that every
element of the Galois group of the end field whose local monodromy acts trivially on the fibre of
`E` acts trivially on the fibre of `D`.

The cover `E` is the coproduct of the cover `q` and of the composite `Z → 𝔾_m,k' → 𝔾_m,k`, where
`Z` is the restriction to `𝔾_m,k'` of a cover of `Spec k'[X]` with `p`-group monodromy inducing
the inverse image of `D` (Katz, Proposition (1.4.2), `artinSchreierCoverComparison`). The theorem
assumes `LaurentKummerGaloisLiftStatement`, which this module does not prove, and the last
clause of `TamePuncturedLineEquivalenceStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry PreGaloisCategory Langlands.CategoryTheory.Galois
  Polynomial

namespace AlgebraicGeometry.Scheme.FiniteEtale

section Relation

variable {Y : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

/-- Related automorphisms fix corresponding points: if `b` and `b'` are related along `ψ` and
the point `z'` of a fibre at `Spec ψ ≫ s` is `Spec ψ ≫ z` for a point `z` of the fibre at `s`,
then `b'` fixes `z'` exactly when `b` fixes `z`. -/
theorem ActRel.smul_eq_self_iff {ψ : Ω →+* Ω'} {s : Spec (.of Ω) ⟶ Y} {s' : Spec (.of Ω') ⟶ Y}
    (hs : s' = Spec.map (CommRingCat.ofHom ψ) ≫ s) {b : Aut (fiber s)} {b' : Aut (fiber s')}
    (h : ActRel ψ b b') (P : Y.FiniteEtale) (z : (fiber s).obj P) (z' : (fiber s').obj P)
    (hz : z'.left = Spec.map (CommRingCat.ofHom ψ) ≫ z.left) : b' • z' = z' ↔ b • z = z := by
  subst hs
  have h1 := h P z z' hz
  constructor
  · intro hb
    rw [hb, hz] at h1
    exact (left_injective_of_specMap_comp ψ s P h1).symm
  · intro hb
    rw [hb, ← hz] at h1
    exact fiber_ext _ h1

/-- **Automorphisms of the fields and paths.** Let `f : X ⟶ Y` be a morphism, `s` a geometric
point of `Y` with values in `Ω`, `x` a geometric point of `X` with values in `Ω'` and
`ψ : Ω → Ω'` a homomorphism. Let `τ`, `α` be ring automorphisms of `Ω`, `Ω'` with
`α ∘ ψ = ψ ∘ τ`, and `b`, `g` automorphisms of the fibre functors at `s`, `x` acting on points by
precomposition with `Spec τ`, `Spec α`. Then `b` and the image of `g` in `π₁(Y, x ≫ f)` are
related along `ψ`. -/
theorem actRel_pullbackPathHom_of_specMap_comm {X : Scheme.{u}} (f : X ⟶ Y) (ψ : Ω →+* Ω')
    {s : Spec (.of Ω) ⟶ Y} {x : Spec (.of Ω') ⟶ X} (τ : Ω ≃+* Ω) (α : Ω' ≃+* Ω')
    (hα : ∀ a, α (ψ a) = ψ (τ a)) (b : Aut (fiber s))
    (hb : ∀ (P : Y.FiniteEtale) (z : (fiber s).obj P),
      (b • z).left = Spec.map (CommRingCat.ofHom (τ : Ω →+* Ω)) ≫ z.left)
    (g : Aut (fiber x))
    (hg : ∀ (P : X.FiniteEtale) (z : (fiber x).obj P),
      (g • z).left = Spec.map (CommRingCat.ofHom (α : Ω' →+* Ω')) ≫ z.left) :
    ActRel ψ b (pullbackPathHom f x g) := by
  intro P z z' hz
  have hw : ((pullbackFiberIso f x).inv.app P z').left ≫ Limits.pullback.fst P.obj.hom f =
      z'.left := by
    rw [pullbackFiberIso_inv_app_left]
    exact Limits.pullback.lift_fst _ _ _
  have hc : Spec.map (CommRingCat.ofHom (α : Ω' →+* Ω')) ≫ Spec.map (CommRingCat.ofHom ψ) =
      Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (τ : Ω →+* Ω)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext a
    exact hα a
  refine (pullbackPathHom_smul_left f x g P z').trans ?_
  refine (congrArg (· ≫ Limits.pullback.fst P.obj.hom f)
    (hg ((Scheme.FiniteEtale.pullback f).obj P) ((pullbackFiberIso f x).inv.app P z'))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Spec.map (CommRingCat.ofHom (α : Ω' →+* Ω')) ≫ ·) (hw.trans hz)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ z.left) hc).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (Spec.map (CommRingCat.ofHom ψ) ≫ ·) (hb P z).symm

end Relation

section Tautological

variable {X Y : Scheme.{u}} (q : Y ⟶ X) [IsFinite q] [Etale q] {Ω : Type u} [Field Ω]
  [IsSepClosed Ω]

/-- The image of `π₁(Y, y)` in `π₁(X, y ≫ q)` fixes the tautological point of the fibre of the
cover `q : Y ⟶ X`. -/
theorem pullbackPathHom_smul_tautologicalPoint (y : Spec (.of Ω) ⟶ Y) (a : Aut (fiber y)) :
    pullbackPathHom q y a • tautologicalPoint q y = tautologicalPoint q y := by
  have hI : ∀ b : (fiber y).obj (ofFiniteEtaleHom (𝟙 Y)), b.left = y := fun b =>
    (Category.comp_id _).symm.trans (fiber_left_comp y b)
  let t₀ : (fiber y).obj (ofFiniteEtaleHom (𝟙 Y)) :=
    fiberMk y (ofFiniteEtaleHom (𝟙 Y)) y (Category.comp_id y)
  have h1 : tautologicalPoint q y = (fiber (y ≫ q)).map
      (pushforwardCoverProj q (ofFiniteEtaleHom (𝟙 Y)))
      (pushforwardPoint q y (ofFiniteEtaleHom (𝟙 Y)) t₀) :=
    fiber_ext _ (Category.comp_id y).symm
  rw [h1, mulAction_naturality]
  refine fiber_ext _ ?_
  rw [fiber_map_left, fiber_map_left, pullbackPathHom_smul_pushforwardPoint, hI,
    pushforwardPoint_left]
  rfl

end Tautological

end AlgebraicGeometry.Scheme.FiniteEtale

namespace Langlands.Henniart.Laumon

open Scheme.FiniteEtale

section Lift

variable (k : Type u) [Field k] (k' : Type u) [Field k'] [Algebra k k'] (n : ℕ) [NeZero n]
  (e : FourierEnd) [NeZero (n : k')] [Module.Finite k k'] [Algebra.IsSeparable k k']

/-- **Local monodromy fixing a point of the Kummer level lifts to `Spec k'((u))`.** Assume
`LaurentKummerGaloisLiftStatement`. Let `k'` be a finite separable extension of a field `k`,
`n ≥ 1` an integer not zero in `k'`, `e` an end and `ψ = endClosureLaurentMap k k' n`. Let `z₀`
be a point of the fibre at `gmEndPoint k e` of the cover `kummerConstantCover k k' n e` of
`𝔾_m,k` with `Spec ψ ≫ z₀ = laurentPoint k' ≫ laurentLoc k'`. If the local monodromy at `e` of an
element `σ` of the Galois group of the end field fixes `z₀`, there is an automorphism `g` of the
fibre functor at `laurentPoint k'` whose image in the fundamental group of `Spec (endField k)`
is related along `ψ` to the action of `σ`. -/
theorem exists_actRel_fieldGaloisToAut_of_smul_eq
    (hLift : LaurentKummerGaloisLiftStatement.{u})
    (z₀ : (fiber (gmEndPoint k e)).obj (kummerConstantCover k k' n e))
    (hz₀ : Spec.map (CommRingCat.ofHom (endClosureLaurentMap k k' n)) ≫ z₀.left =
      laurentPoint k' ≫ laurentLoc k')
    (σ : Gal(endGenericClosure k/endField k)) (hσ : gmLocalMonodromy k e σ • z₀ = z₀) :
    ∃ g : Aut (fiber (laurentPoint k')),
      ActRel (endClosureLaurentMap k k' n)
        (fieldGaloisToAut (endField k) (endGenericClosure k) σ)
        (pullbackPathHom (Spec.map (CommRingCat.ofHom (endKummerMap k k' n)))
          (laurentPoint k') g) := by
  obtain ⟨c, a, hz, -, -⟩ := exists_eq_gmSpecHom_of_fiber z₀
  obtain ⟨hfc, hfa⟩ := (gmLocalMonodromy_smul_eq_self_iff σ z₀ hz).mp hσ
  have hz₀' : gmSpecHom ((endClosureLaurentMap k k' n).comp c)
      (Units.map (endClosureLaurentMap k k' n) a) =
      gmSpecHom ((algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k'))).comp
        (HahnSeries.C : k' →+* LaurentSeries k'))
        (Units.map (algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k')))
          (laurentUnit k')⁻¹) :=
    (specMap_comp_gmSpecHom (endClosureLaurentMap k k' n) c a).symm.trans
      ((congrArg (Spec.map (CommRingCat.ofHom (endClosureLaurentMap k k' n)) ≫ ·) hz.symm).trans
        (hz₀.trans (specMap_comp_gmSpecHom
          (algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k')))
          (HahnSeries.C : k' →+* LaurentSeries k') (laurentUnit k')⁻¹)))
  obtain ⟨h1, h2⟩ := gmSpecHom_injective hz₀'
  have hinj : Function.Injective (endClosureLaurentMap k k' n) :=
    (endClosureLaurentMap k k' n).injective
  -- the image of the inverse of `a` is the variable
  have h3 : endClosureLaurentMap k k' n ((a⁻¹ : (AlgebraicClosure (endGenericClosure k))ˣ) :
      AlgebraicClosure (endGenericClosure k)) =
      algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k'))
        (HahnSeries.single 1 1) := by
    have h := congrArg (fun w : (AlgebraicClosure (LaurentSeries k'))ˣ =>
      ((w⁻¹ : (AlgebraicClosure (LaurentSeries k'))ˣ) : AlgebraicClosure (LaurentSeries k'))) h2
    simp only [← map_inv, inv_inv] at h
    exact h
  obtain ⟨α, hαΛ, hαψ⟩ := hLift k k' n (NeZero.ne (n : k')) (endClosureLaurentMap k k' n)
    (endClosureLaurentMap_algebraMap k k' n)
    (fieldGaloisLift (endField k) (endGenericClosure k) σ).toRingEquiv
    (fun x => (fieldGaloisLift (endField k) (endGenericClosure k) σ).commutes x)
    (fun x c' hx => by
      have hxc : x = c c' := hinj (hx.trans (RingHom.congr_fun h1 c').symm)
      rw [hxc]
      exact hfc c')
    (fun x hx => by
      have hxa : x = ((a⁻¹ : (AlgebraicClosure (endGenericClosure k))ˣ) :
          AlgebraicClosure (endGenericClosure k)) := hinj (hx.trans h3.symm)
      rw [hxa, Units.val_inv_eq_inv_val]
      exact (map_inv₀ _ _).trans (congrArg (·⁻¹) hfa))
  have hfix : Spec.map (CommRingCat.ofHom (α : AlgebraicClosure (LaurentSeries k') →+*
      AlgebraicClosure (LaurentSeries k'))) ≫ laurentPoint k' = laurentPoint k' := by
    rw [laurentPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext y
    exact hαΛ y
  refine ⟨fiberAutOfRingEquiv (laurentPoint k') α hfix, ?_⟩
  exact actRel_pullbackPathHom_of_specMap_comm _ (endClosureLaurentMap k k' n)
    (fieldGaloisLift (endField k) (endGenericClosure k) σ).toRingEquiv α hαψ _
    (fun P z => fieldGaloisToAut_hom_app_left (endField k) (endGenericClosure k) σ P z) _
    (fiberAutOfRingEquiv_smul_left (laurentPoint k') α hfix)

end Lift

section Special

variable (k : Type u) [Field k] [Finite k] (k' : Type u) [Field k'] [Algebra k k'] (n : ℕ)
  [NeZero n] (e : FourierEnd) [NeZero (n : k')] [Module.Finite k k'] [Algebra.IsSeparable k k']

/-- **A special cover for a cover of the punctured end with `p`-group monodromy above a Kummer
level.** Assume `LaurentKummerGaloisLiftStatement`. Let `k` be a finite field of characteristic
`p`, `k'` a finite separable extension, `n ≥ 1` an integer not zero in `k'` and `e` an end, and
suppose that every element of the geometric fundamental group of `𝔾_m,k` at `gmEndPoint k e` is,
modulo the automorphisms acting trivially on the covers tame at `0` and at `∞`, the local
monodromy of an element of the inertia group of the end field. Let `D` be a finite étale cover of
the punctured end whose inverse image to `Spec k'((u))` under `endKummerMap k k' n` has `p`-group
monodromy. Then there is a special cover `E` of `𝔾_m,k` relative to `e` such that every `σ` whose
local monodromy at `e` acts trivially on the fibre of `E` acts trivially on the fibre of `D`. -/
theorem exists_specialCover_of_hasPGroupMonodromy_pullback
    (hLift : LaurentKummerGaloisLiftStatement.{u})
    (hT4 : ∀ g ∈ gmGeometricSubgroup k (gmEndPoint k e),
      ∃ σ ∈ (endUnramifiedField k).fixingSubgroup,
        g⁻¹ * gmLocalMonodromy k e σ ∈ coverKernel (gmEndPoint k e)
          (fun E => IsTameCoverAt k .zero E ∧ IsTameCoverAt k .infinity E))
    (D : (puncturedEnd k e).FiniteEtale)
    (hD : HasPGroupMonodromy (ringChar k) (laurentPoint k')
      ((Scheme.FiniteEtale.pullback
        (Spec.map (CommRingCat.ofHom (endKummerMap k k' n)))).obj D)) :
    ∃ E : (gmOpen k : Scheme.{u}).FiniteEtale, specialCover k e E ∧
      ∀ σ : Gal(endGenericClosure k/endField k),
        gmLocalMonodromy k e σ ∈ fiberKernel (fiber (gmEndPoint k e)) E →
          fieldGaloisToAut (endField k) (endGenericClosure k) σ ∈
            fiberKernel (fiber (fieldGeometricPoint (endField k) (endGenericClosure k))) D := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have hchar : ((ringChar k : ℕ) : k') = 0 := by
    rw [← map_natCast (algebraMap k k'), CharP.cast_eq_zero, map_zero]
  have hconn : ConnectedSpace (Spec (.of k')) := inferInstance
  obtain ⟨hconnP, -, hAS⟩ := artinSchreierCoverComparison (ringChar k) k' hchar hconn
  obtain ⟨-, -, -, hess⟩ := hAS _ (laurentPoint k')
  obtain ⟨Ē, hĒ, ⟨i⟩⟩ := hess _ hD
  refine ⟨pushforwardCover (kummerConstantMap k k' n e)
    ((Scheme.FiniteEtale.pullback (gmToSpecPolynomial k')).obj Ē) ⨿
      kummerConstantCover k k' n e, ?_, ?_⟩
  · refine specialCover_of_tame_level k e hT4 (kummerConstantCover k k' n e)
      (isTameCoverAt_kummerConstantCover .zero) (isTameCoverAt_kummerConstantCover .infinity) _
      (isTameCoverAt_coprod k _ (isTameCoverAt_opposite_pushforwardCover k k' n e Ē)
        (isTameCoverAt_kummerConstantCover e.opposite)) ?_
    intro g hg
    obtain ⟨m, hm⟩ := exists_pow_mem_fiberKernel_pushforwardCover (kummerConstantMap k k' n e)
      (ringChar k) ((Scheme.FiniteEtale.pullback (gmToSpecPolynomial k')).obj Ē)
      (fun z => hasPGroupMonodromy_pullback (gmToSpecPolynomial k') z (ringChar k)
        (hasPGroupMonodromy_of_hasPGroupMonodromy _ (ringChar k) _ hĒ))
      (gmEndPoint k e) g hg
    refine ⟨m, ?_⟩
    rw [fiberKernel_coprod]
    exact ⟨hm, Subgroup.pow_mem _ hg _⟩
  · intro σ hσ
    rw [fiberKernel_coprod] at hσ
    obtain ⟨hσ0, hσq⟩ := hσ
    have hs := laurentPoint_comp_laurentLoc_comp_kummerConstantMap k k' n e
    obtain ⟨z₀, hz₀, -⟩ := existsUnique_specMap_comp_left (endClosureLaurentMap k k' n)
      (gmEndPoint k e) (kummerConstantCover k k' n e)
      (fiberMk _ (kummerConstantCover k k' n e) (laurentPoint k' ≫ laurentLoc k') hs)
    obtain ⟨g, hg⟩ := exists_actRel_fieldGaloisToAut_of_smul_eq k k' n e hLift z₀ hz₀ σ
      ((mem_fiberKernel_iff _).mp hσq z₀)
    have hrel := actRel_gmLocalMonodromy_of_actRel_fieldGaloisToAut k k' n e σ g hg
    have h2 := mem_fiberKernel_of_pullbackPathHom_mem_fiberKernel_pushforwardCover
      (kummerConstantMap k k' n e) (laurentPoint k' ≫ laurentLoc k') _ _
      ((hrel.mem_fiberKernel_iff hs _).mp hσ0)
    rw [mem_fiberKernel_pullback_iff] at h2
    have hpt : (laurentPoint k' ≫ laurentLoc k') ≫ gmToSpecPolynomial k' =
        laurentPoint k' ≫ Spec.map (CommRingCat.ofHom (artinSchreierLaurentHom k')) := by
      rw [Category.assoc, laurentLoc_comp_gmToSpecPolynomial]
    have r1 := actRel_pullbackPathHom_comp (laurentLoc k') (gmToSpecPolynomial k')
      (laurentPoint k') g
    have r2 := actRel_pullbackPathHom_of_eq (laurentLoc_comp_gmToSpecPolynomial k')
      (laurentPoint k') g
    have r12 := ActRel.id_trans (Category.assoc _ _ _).symm r1 r2
    have h3 := (r12.mem_fiberKernel_iff (eq_specMap_id_comp hpt) Ē).mp h2
    rw [← mem_fiberKernel_pullback_iff, fiberKernel_eq_of_iso _ i,
      mem_fiberKernel_pullback_iff] at h3
    exact (hg.mem_fiberKernel_iff (laurentPoint_comp_specMap_endKummerMap k k' n) D).mpr h3

end Special

end Langlands.Henniart.Laumon
