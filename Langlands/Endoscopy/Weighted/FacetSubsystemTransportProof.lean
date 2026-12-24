import Langlands.Endoscopy.Weighted.FacetSubsystem
import Langlands.Endoscopy.Weighted.FacetSubsystemExpansion

/-! # Restriction of a realized transport to a compatible subgroup chart: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

/-- Extension by zero of the zero family is zero. -/
theorem insertRoots_zero {D : BasedDatum} {R S : Set D.I} (h : S ⊆ R) {L : Type*} [Zero L] :
    insertRoots h (0 : S → L) = 0 := by
  funext a
  by_cases ha : a.val ∈ S <;> simp [insertRoots, ha]

/-- Extension by zero of a basis vector of the smaller root set is the basis vector
of the included root. -/
theorem insertRoots_single {D : BasedDatum} {R S : Set D.I} (h : S ⊆ R) {L : Type*} [Zero L]
    (a : S) (c : L) : insertRoots h (Pi.single a c) = Pi.single (Set.inclusion h a) c := by
  funext b
  by_cases hb : b.val ∈ S
  · have hb' : b = Set.inclusion h ⟨b.val, hb⟩ := rfl
    rw [hb', insertRoots_inclusion]
    by_cases hab : (⟨b.val, hb⟩ : S) = a
    · rw [hab, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hab, Pi.single_eq_of_ne ((Set.inclusion_injective h).ne hab)]
  · have hne : b ≠ Set.inclusion h a := fun e => hb (e ▸ a.property)
    simp [insertRoots, hb, Pi.single_eq_of_ne hne]

/-- Character values are multiplicative in the character. -/
private theorem characterValue_add {L : Type u} [Field L]
    {T : CommGroupScheme (Spec (CommRingCat.of L))}
    (χ ψ : characterLattice T) (s : Lie.AffinePoints T.toGrp L) :
    Lie.characterValue (χ + ψ) s = Lie.characterValue χ s * Lie.characterValue ψ s := by
  unfold Lie.characterValue
  rw [← map_mul]
  exact congrArg _ (comp_groupHom_add s χ ψ)

namespace Chart.Restricts

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {E : Chart S P} {h : S ⊆ R} {j : E.G ⟶ C.G} (hr : C.Restricts E h j)
  {t : Transport R k}

local notation "K" => SeparableClosure F

include hr in
/-- The closed embedding is injective on geometric points. -/
theorem comp_injective :
    Function.Injective (fun b : GeometricLie.Points K E.G => b ≫ j.hom.hom) := by
  let : Mono j.hom.hom := hr.closed.mono_overHom
  intro b b' e
  exact (cancel_mono j.hom.hom).mp e

/-- The geometric differential commutes with the Galois action. -/
theorem map_galois (σ : Gal(K/F)) (Y : Additive (lieKernel E.G K)) :
    Lie.targetMapLinear j K (σ • Y) = σ • Lie.targetMapLinear j K Y :=
  lieKernelHomLinear_map j σ.toAlgHom Y

/-- The closed embedding commutes with the Galois action on geometric points. -/
theorem galois_comp (σ : Gal(K/F)) (b : GeometricLie.Points K E.G) :
    (σ • b) ≫ j.hom.hom = σ • (b ≫ j.hom.hom) :=
  (LeviCoverIndexProof.conjugate_comp j σ b).symm

include hr in
/-- The differential carries each surviving root vector to the ambient one. -/
theorem map_root (a : S) : Lie.targetMapLinear j K (E.root a) = C.root (Set.inclusion h a) := by
  have hE := (LinearEquiv.symm_apply_eq _).mp (Denominator.expand_symm_root E a)
  have hC := (LinearEquiv.symm_apply_eq _).mp
    (Denominator.expand_symm_root C (Set.inclusion h a))
  rw [hE, hr.expand, hC, insertRoots_single]

include hr in
/-- Each torus point of the subgroup chart lies over a torus point of the ambient chart
with the same character values. -/
theorem exists_lift (b : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K) :
    ∃ a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      E.point b ≫ j.hom.hom = C.point a ∧
        ∀ χ : D.X, Lie.characterValue (E.L.weight χ) b = Lie.characterValue (C.L.weight χ) a := by
  let φ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj C.p.torus) →+
      Additive Kˣ :=
    { toFun := fun ψ => Additive.ofMul (Lie.characterValue (E.L.weight (C.L.weight.symm ψ)) b)
      map_zero' := by
        rw [map_zero, map_zero, Lie.characterValue_zero]
        rfl
      map_add' := fun ψ ψ' => by
        rw [map_add, map_add, characterValue_add]
        rfl }
  obtain ⟨a, ha⟩ := EquivariantCharacterValueDescent.exists_characterValue_eq C.p.isSplitTorus φ
  have hv : ∀ χ : D.X,
      Lie.characterValue (E.L.weight χ) b = Lie.characterValue (C.L.weight χ) a := by
    intro χ
    rw [ha]
    change _ = Lie.characterValue (E.L.weight (C.L.weight.symm (C.L.weight χ))) b
    rw [LinearEquiv.symm_apply_apply]
  obtain ⟨b', eb, vb⟩ := hr.torus a
  have hbb : b' = b := by
    apply EquivariantCharacterValueDescent.eq_of_characterValue_eq E.p.isSplitTorus
    intro ψ
    obtain ⟨χ, rfl⟩ := E.L.weight.surjective ψ
    rw [vb χ, hv χ]
  exact ⟨a, hbb ▸ eb, hv⟩

/-- The ambient transport restricted to the surviving roots, `Chart.Subsystem.transport`
for the subsystem `hr.subsystem`, is realized by the subgroup chart. -/
theorem realizes (ht : C.Realizes t) : E.Realizes (hr.subsystem.transport ht) where
  torus τ σ hσ b := by
    obtain ⟨a, ea, va⟩ := hr.exists_lift b
    obtain ⟨a', e', v'⟩ := ht.torus τ σ hσ a
    obtain ⟨b', eb', vb'⟩ := hr.torus a'
    refine ⟨b', ?_, fun χ => ?_⟩
    · apply hr.comp_injective
      change (σ • E.point b) ≫ j.hom.hom = E.point b' ≫ j.hom.hom
      rw [eb', galois_comp, ea, e']
    · calc σ (Lie.characterValue (E.L.weight χ) b : K)
          = σ (Lie.characterValue (C.L.weight χ) a : K) := by rw [va χ]
        _ = (Lie.characterValue (C.L.weight (t.weight τ χ)) a' : K) := v' χ
        _ = (Lie.characterValue (E.L.weight (t.weight τ χ)) b' : K) := by rw [vb']
  tangent τ σ hσ X := by
    apply hr.subsystem.injective
    rw [map_galois, hr.expand, hr.expand, insertRoots_zero]
    exact ht.tangent τ σ hσ X
  multiplier τ σ hσ a := by
    obtain ⟨c, hc, hm⟩ := ht.multiplier τ σ hσ (Set.inclusion h a)
    refine ⟨c, hc, hr.subsystem.injective ?_⟩
    have e₁ := map_galois (j := j) σ (E.root a)
    rw [hr.map_root] at e₁
    have e₂ := LinearMap.map_smul (Lie.targetMapLinear j K) c.val.val
      (E.root ((hr.subsystem.transport ht).index τ a))
    rw [hr.map_root] at e₂
    exact e₁.trans (hm.trans e₂.symm)
  tame σ hσ a := by
    apply hr.subsystem.injective
    rw [map_galois, hr.map_root]
    exact ht.tame σ hσ (Set.inclusion h a)

end Chart.Restricts

/-- Galois descent on an inherited chart is restriction of the common table. -/
theorem subsystemTransportStatement : SubsystemTransportStatement.{i,x,y,r,u} := by
  intro D R S k _ _ F _ _ _ _ A B P C E t ht h j hr
  exact ⟨hr.subsystem.transport ht, hr.subsystem.restricts ht, hr.realizes ht⟩

end Langlands.Endoscopy.Weighted.Facet
