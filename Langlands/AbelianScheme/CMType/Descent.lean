import Langlands.AbelianScheme.CMType.GoodReduction
import Langlands.AbelianScheme.FiniteFieldHomDescent
import Langlands.AbelianScheme.FiniteFieldModel
import Langlands.AbelianScheme.RationalBaseChangeFaithfulness

/-! # Descent of integral multiplication along an algebraic extension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 240000

namespace Langlands.AbelianScheme.CM

variable {S T U : Scheme}

/-- The comparison from direct to iterated pullback for a commutative triangle. -/
def comparison (b : T ⟶ S) (c : U ⟶ T) {d : U ⟶ S}
    (h : c ≫ b = d) (A : AbelianScheme S) :
    (baseChange d).obj A ≅ (baseChange c).obj ((baseChange b).obj A) :=
  h ▸ baseChangeCompIso b c A

theorem comparison_naturality (b : T ⟶ S) (c : U ⟶ T) {d : U ⟶ S}
    (h : c ≫ b = d) {A B : AbelianScheme S} (f : A ⟶ B) :
    (baseChange d).map f ≫ (comparison b c h B).hom =
      (comparison b c h A).hom ≫ (baseChange c).map ((baseChange b).map f) := by
  subst d
  exact (baseChangeCompNatIso b c).hom.naturality f

-- The pullback argument from FiniteFieldHomDescent, specialized to endomorphisms.
private theorem liftEnd (c : T ⟶ S) [(Over.pullback c).Faithful]
    {A : AbelianScheme T} {B : AbelianScheme S}
    (e : A ≅ (baseChange c).obj B) (f : A ⟶ A) (g : B.X ⟶ B.X)
    (h : (hom e.hom ≫ pullback.fst B.X.hom c) ≫ g.left =
      hom f ≫ (hom e.hom ≫ pullback.fst B.X.hom c)) :
    ∃ (f₀ : B ⟶ B), f ≫ e.hom = e.hom ≫ (baseChange c).map f₀ := by
  let P := Over.pullback c
  let u := (groupHom e.hom).hom.hom
  let v := (groupHom e.inv).hom.hom
  let w := (groupHom f).hom.hom
  have hπ : (P.map g).left ≫ pullback.fst B.X.hom c =
      pullback.fst B.X.hom c ≫ g.left := by
    simp only [P, Over.pullback_map_left, pullback.lift_fst]
  have he : u ≫ P.map g = w ≫ u := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (hom e.hom ≫ (P.map g).left) ≫ pullback.fst B.X.hom c =
        (hom f ≫ hom e.hom) ≫ pullback.fst B.X.hom c
      rw [Category.assoc, hπ, Category.assoc, ← Category.assoc (hom e.hom)]
      exact h
    · exact (Over.w (u ≫ P.map g)).trans (Over.w (w ≫ u)).symm
  have hinv : v ≫ u = 𝟙 _ := congrArg (fun a => (groupHom a).hom.hom) e.inv_hom_id
  have hm : P.map g = v ≫ w ≫ u := by
    have H := congrArg (fun a => v ≫ a) he
    rwa [← Category.assoc v u, hinv, Category.id_comp] at H
  have : IsMonHom (P.map g) := by rw [hm]; infer_instance
  let := GroupScheme.GaloisCocharacterDescent.isMonHom_of_faithfulMap P g
  refine ⟨Additive.ofMul (Grp.homMk g), ?_⟩
  apply Additive.toMul.injective
  apply Grp.hom_ext
  exact he.symm

private theorem comparison_proj (b : T ⟶ S) (c : U ⟶ T) {d : U ⟶ S}
    (h : c ≫ b = d) (A : AbelianScheme S) :
    let q := hom (comparison b c h A).hom ≫ pullback.fst ((baseChange b).obj A).X.hom c
    q ≫ pullback.fst A.X.hom b = pullback.fst A.X.hom d ∧
    q ≫ pullback.snd A.X.hom b = pullback.snd A.X.hom d ≫ c := by
  subst d
  constructor
  · rw [Category.assoc]
    exact ConnectedEtaleRationalHomDescent.hom_baseChangeCompIso_hom_fst b c A
  · let e := baseChangeCompIso b c A
    let B := (baseChange b).obj A
    change (hom e.hom ≫ pullback.fst B.X.hom c) ≫ B.X.hom = _
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (fun z => z ≫ c) (Over.w (groupHom e.hom).hom.hom)

variable {F k : Type} [Field F] [Field k] [Algebra F k] [Algebra.IsAlgebraic F k]

private theorem descendEnd (A : AbelianScheme (Spec (.of F)))
    (f : (baseChange (Spec.algebraMap F k)).obj A ⟶ (baseChange (Spec.algebraMap F k)).obj A) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra L k) (_ : IsScalarTower F L k)
      (_ : Module.Finite F L) (h : Spec.algebraMap L k ≫ Spec.algebraMap F L = Spec.algebraMap F k)
      (f₀ : (baseChange (Spec.algebraMap F L)).obj A ⟶ (baseChange (Spec.algebraMap F L)).obj A),
      let e := comparison (Spec.algebraMap F L) (Spec.algebraMap L k) h A
      f ≫ e.hom = e.hom ≫ (baseChange (Spec.algebraMap L k)).map f₀ := by
  let d := Spec.algebraMap F k
  have hf : hom f ≫ pullback.snd A.X.hom d = pullback.snd A.X.hom d := Over.w (groupHom f).hom.hom
  obtain ⟨R, hR, -, g, hg, hcomp⟩ :=
    exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
      A.X.hom A.X.hom (hom f) hf ∅
  let L : IntermediateField F k :=
    (show R.IsAlgebraic from fun x _ => Algebra.IsAlgebraic.isAlgebraic x).toIntermediateField
  have : Algebra.IsIntegral F L := inferInstance
  have : Algebra.FiniteType F L := (Subalgebra.fg_iff_finiteType R).mp hR
  let b := Spec.algebraMap F L
  let c := Spec.algebraMap L k
  have h : c ≫ b = d := by
    dsimp [b, c, d, Spec.algebraMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq F L k]
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, Algebra.IsIntegral.finite, h, ?_⟩
  let := GroupScheme.GaloisCocharacterDescent.faithful_algebraPullback L k
  have hp := comparison_proj b c h A
  exact liftEnd c (comparison b c h A) f (Over.homMk g hg) (hcomp _ _ hp.1 hp.2 hp.1 hp.2)

variable (F) in
private theorem descendObject (A : AbelianScheme (Spec (.of k))) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : Algebra K k) (_ : IsScalarTower F K k)
      (_ : Module.Finite F K) (B : AbelianScheme (Spec (.of K))),
      Nonempty (A ≅ (baseChange (Spec.algebraMap K k)).obj B) := by
    obtain ⟨R, ⟨t, ht⟩, B, ⟨e⟩⟩ := subalgebraDescent (CommRingCat.of k) A
    let K := IntermediateField.adjoin F (t : Set k)
    have hK : Module.Finite F K := IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral)
    have hR : R ≤ K.toSubalgebra.restrictScalars ℤ := by
      rw [← ht]
      exact Algebra.adjoin_le (IntermediateField.subset_adjoin F _)
    let b := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hR).toRingHom)
    have hbc : Spec.algebraMap K k ≫ b = Spec.algebraMap R k := by
      rw [← Spec.map_comp]; rfl
    exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hK, (baseChange b).obj B, ⟨e ≪≫ comparison b _ hbc B⟩⟩

variable (F) in
private theorem descendFinset (A : AbelianScheme (Spec (.of k))) (s : Finset (End A)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : Algebra K k) (_ : IsScalarTower F K k)
      (_ : Module.Finite F K) (B : AbelianScheme (Spec (.of K))) (e : A ≅ (baseChange (Spec.algebraMap K k)).obj B),
      ∀ f ∈ s, ∃ g : B ⟶ B, f.asHom ≫ e.hom = e.hom ≫ (baseChange (Spec.algebraMap K k)).map g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨K, _, _, _, _, hK, B, ⟨e⟩⟩ := descendObject F A
    exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hK, B, e, by simp⟩
  | @insert f s _ ih =>
    obtain ⟨K, _, _, _, _, hK, B, e, hs⟩ := ih
    let : Algebra.IsAlgebraic K k := Algebra.IsAlgebraic.tower_top (K := F) K
    obtain ⟨L, _, _, _, _, hL, h, g, hg⟩ := descendEnd B ((transport e f).asHom)
    let : Module.Finite K L := hL
    let b := Spec.algebraMap K L
    let c := Spec.algebraMap L k
    let i := comparison b c h B
    let : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
    let : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have ht : IsScalarTower F L k := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap F k x = algebraMap L k (algebraMap K L (algebraMap F K x))
      rw [← IsScalarTower.algebraMap_apply K L k, ← IsScalarTower.algebraMap_apply F K k]
    refine ⟨L, inferInstance, inferInstance, inferInstance, ht, Module.Finite.trans K L, (baseChange b).obj B, e ≪≫ i, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · subst x
      refine ⟨g, ?_⟩
      change f.asHom ≫ e.hom ≫ i.hom = (e.hom ≫ i.hom) ≫ (baseChange c).map g
      rw [← Category.assoc, transport_hom e f, Category.assoc, Category.assoc]
      exact congrArg (fun t => e.hom ≫ t) hg
    · obtain ⟨y, hy⟩ := hs x hx
      refine ⟨(baseChange b).map y, ?_⟩
      change x.asHom ≫ e.hom ≫ i.hom = (e.hom ≫ i.hom) ≫ (baseChange c).map ((baseChange b).map y)
      rw [← Category.assoc, hy, Category.assoc, Category.assoc]
      exact congrArg (fun t => e.hom ≫ t) (comparison_naturality b c h y)

private theorem liftGenerators {O R T : Type*} [Ring O] [Ring R] [Ring T]
    (r : R →+* T) (hi : Function.Injective r) (t : O →+* T) (s : Finset O)
    (hs : Submodule.span ℤ (s : Set O) = ⊤) (h : ∀ z ∈ s, ∃ y, r y = t z) :
    ∃ b : O →+* R, ∀ x, r (b x) = t x := by
  apply liftAction r hi t
  let D := (LinearMap.range r.toIntAlgHom.toLinearMap).comap t.toIntAlgHom.toLinearMap
  have hD : ⊤ ≤ D := by
    rw [← hs]
    exact Submodule.span_le.mpr (fun z hz => h z hz)
  exact fun x => hD (Submodule.mem_top : x ∈ (⊤ : Submodule ℤ O))

/-- Simultaneous descent of an abelian variety and a module-finite integral action. -/
theorem descendAction (F : Type) [Field F] [Algebra F k] [Algebra.IsAlgebraic F k]
    (A : AbelianScheme (Spec (.of k))) {O : Type} [Ring O] [Module.Finite ℤ O]
    (a : O →+* End A) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : Algebra K k) (_ : IsScalarTower F K k)
      (_ : Module.Finite F K) (B : AbelianScheme (Spec (.of K))) (b : O →+* End B)
      (e : A ≅ (baseChange (Spec.algebraMap K k)).obj B),
      ∀ x, (a x).asHom ≫ e.hom = e.hom ≫ (baseChange (Spec.algebraMap K k)).map (b x).asHom := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ O).FG)
  obtain ⟨K, _, _, _, _, hK, B, e, he⟩ := descendFinset F A (s.image a)
  let c := Spec.algebraMap K k
  let := GroupScheme.GaloisCocharacterDescent.faithful_algebraPullback K k
  have hi : Function.Injective (baseChangeEnd c B) := by
    intro f g h
    exact End.ext (baseChange_map_injective_of_faithful_over c (congrArg End.asHom h))
  let t := (transport e).comp a
  have hall (z : O) (hz : z ∈ s) : ∃ y, baseChangeEnd c B y = t z := by
    obtain ⟨g, hg⟩ := he (a z) (Finset.mem_image_of_mem a hz)
    refine ⟨End.of g, End.ext ?_⟩
    apply (cancel_epi e.hom).mp
    change e.hom ≫ (baseChange c).map g = e.hom ≫ (transport e (a z)).asHom
    rw [← transport_hom]
    exact hg.symm
  obtain ⟨b, hb⟩ := liftGenerators _ hi t s hs hall
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, hK, B, b, e, fun x => ?_⟩
  change _ = e.hom ≫ (baseChangeEnd c B (b x)).asHom
  rw [hb]
  exact transport_hom e _

end Langlands.AbelianScheme.CM
