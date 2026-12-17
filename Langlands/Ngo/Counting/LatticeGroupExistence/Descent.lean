import Langlands.Ngo.Counting.LatticeGroupExistence
import Langlands.GroupScheme.NormalQuotientGroup

/-! # Group and sheaf descent for an étale coset projection

The descent argument of `Langlands.GroupScheme.NormalQuotientGroup` works
with a locally finitely presented cover in place of a quasi-compact one.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting.LatticeQuotient
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Descent

variable {S : Scheme.{u}} (G : GroupScheme S)
variable (H : SubgroupFunctor G) (hn : H.IsNormal)
variable {Q : Over S} (q : G.X ⟶ Q)
variable (hfib : ∀ (T : Over S) (g h : T ⟶ G.X),
  g ≫ q = h ≫ q ↔ g⁻¹ * h ∈ H.carrier T)

private abbrev coverProperty : MorphismProperty Scheme.{u} :=
  @LocallyOfFinitePresentation ⊓ (@Flat ⊓ @Surjective)

variable [LocallyOfFinitePresentation q.left] [Flat q.left] [Surjective q.left]

set_option backward.isDefEq.respectTransparency false in
/-- The product of the quotient projection with itself is an effective epimorphism. -/
theorem effectiveEpi_tensorHom : EffectiveEpi (q ⊗ₘ q).left := by
  have hp : coverProperty (q ⊗ₘ q).left :=
    MorphismProperty.pullbackMap (P := coverProperty)
      ⟨inferInstance, inferInstance, inferInstance⟩
      ⟨inferInstance, inferInstance, inferInstance⟩
      (Over.w q).symm (Over.w q).symm
  let : LocallyOfFinitePresentation (q ⊗ₘ q).left := hp.1
  let : Flat (q ⊗ₘ q).left := hp.2.1
  let : Surjective (q ⊗ₘ q).left := hp.2.2
  infer_instance

/-- Equality can be checked after pulling back the cover along any test point. -/
theorem hom_ext_of_lift {T Y : Over S} (x : T ⟶ Q)
    (f f' : T ⟶ Y)
    (he : ∀ (V : Over S) (b : V ⟶ T) (g : V ⟶ G.X),
      b ≫ x = g ≫ q → b ≫ f = b ≫ f') : f = f' := by
  let V : Over S := Over.mk (pullback.fst x.left q.left ≫ T.hom)
  let b : V ⟶ T := Over.homMk (pullback.fst x.left q.left) rfl
  let g : V ⟶ G.X := Over.homMk (pullback.snd x.left q.left) (by
    rw [← Over.w q, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w x]
    rfl)
  have : Epi b.left := by
    change Epi (pullback.fst x.left q.left)
    infer_instance
  have : Epi b := Over.epi_of_epi_left b
  apply (cancel_epi b).mp
  exact he V b g (Over.OverMorphism.ext pullback.condition)

include hn hfib

/-- The multiplication on the quotient, descended as a scheme morphism. -/
def mulSchemeHom : (Q ⊗ Q).left ⟶ Q.left :=
  haveI := effectiveEpi_tensorHom G q
  EffectiveEpi.desc (q ⊗ₘ q).left (μ[G.X] ≫ q).left
    (fun f f' he => NormalQuotient.mul_preserves_scheme_fibers G H hn q hfib f f' he)

@[reassoc]
theorem fac_mulSchemeHom :
    (q ⊗ₘ q).left ≫ mulSchemeHom G H hn q hfib = (μ[G.X] ≫ q).left :=
  haveI := effectiveEpi_tensorHom G q
  EffectiveEpi.fac _ _ _

/-- The descended multiplication over the original base. -/
def mulHom : Q ⊗ Q ⟶ Q :=
  Over.homMk (mulSchemeHom G H hn q hfib) (by
    have := effectiveEpi_tensorHom G q
    apply (cancel_epi (q ⊗ₘ q).left).mp
    rw [fac_mulSchemeHom_assoc, Over.w, Over.w])

@[reassoc]
theorem fac_mulHom : (q ⊗ₘ q) ≫ mulHom G H hn q hfib = μ[G.X] ≫ q :=
  Over.OverMorphism.ext (fac_mulSchemeHom G H hn q hfib)

/-- The inverse on the quotient, descended as a scheme morphism. -/
def invSchemeHom : Q.left ⟶ Q.left :=
  EffectiveEpi.desc q.left (ι[G.X] ≫ q).left
    (fun f f' he => NormalQuotient.inv_preserves_scheme_fibers G H hn q hfib f f' he)

@[reassoc]
theorem fac_invSchemeHom :
    q.left ≫ invSchemeHom G H hn q hfib = (ι[G.X] ≫ q).left :=
  EffectiveEpi.fac _ _ _

/-- The descended inverse over the original base. -/
def invHom : Q ⟶ Q :=
  Over.homMk (invSchemeHom G H hn q hfib) (by
    apply (cancel_epi q.left).mp
    rw [fac_invSchemeHom_assoc, Over.w, Over.w])

@[reassoc]
theorem fac_invHom : q ≫ invHom G H hn q hfib = ι[G.X] ≫ q :=
  Over.OverMorphism.ext (fac_invSchemeHom G H hn q hfib)

/-- Multiplication evaluated on arbitrary test points. -/
def mulPoint {T : Over S} (x y : T ⟶ Q) : T ⟶ Q :=
  lift x y ≫ mulHom G H hn q hfib

/-- Inversion evaluated on arbitrary test points. -/
def invPoint {T : Over S} (x : T ⟶ Q) : T ⟶ Q :=
  x ≫ invHom G H hn q hfib

/-- The unit on arbitrary test points is the image of the original unit. -/
def onePoint (T : Over S) : T ⟶ Q := (1 : T ⟶ G.X) ≫ q

theorem mulPoint_lift {T : Over S} (a b : T ⟶ G.X) :
    mulPoint G H hn q hfib (a ≫ q) (b ≫ q) = (a * b) ≫ q := by
  rw [mulPoint, ← lift_map_assoc, fac_mulHom]
  rfl

theorem invPoint_lift {T : Over S} (a : T ⟶ G.X) :
    invPoint G H hn q hfib (a ≫ q) = a⁻¹ ≫ q := by
  rw [invPoint, Category.assoc, fac_invHom]
  rfl

theorem mulPoint_naturality {T V : Over S} (b : V ⟶ T) (x y : T ⟶ Q) :
    b ≫ mulPoint G H hn q hfib x y =
      mulPoint G H hn q hfib (b ≫ x) (b ≫ y) := by
  rw [mulPoint, mulPoint, ← Category.assoc, comp_lift]

theorem invPoint_naturality {T V : Over S} (b : V ⟶ T) (x : T ⟶ Q) :
    b ≫ invPoint G H hn q hfib x = invPoint G H hn q hfib (b ≫ x) :=
  (Category.assoc _ _ _).symm

omit hn hfib [LocallyOfFinitePresentation q.left] [Flat q.left] [Surjective q.left] in
theorem onePoint_naturality {T V : Over S} (b : V ⟶ T) :
    b ≫ onePoint G q T = onePoint G q V := by
  rw [onePoint, onePoint, ← Category.assoc, MonObj.comp_one]

theorem one_mulPoint {T : Over S} (x : T ⟶ Q) :
    mulPoint G H hn q hfib (onePoint G q T) x = x := by
  apply hom_ext_of_lift G q x
  intro V b a hb
  rw [mulPoint_naturality, onePoint_naturality, hb, onePoint, mulPoint_lift, one_mul]

theorem mulPoint_one {T : Over S} (x : T ⟶ Q) :
    mulPoint G H hn q hfib x (onePoint G q T) = x := by
  apply hom_ext_of_lift G q x
  intro V b a hb
  rw [mulPoint_naturality, onePoint_naturality, hb, onePoint, mulPoint_lift, mul_one]

theorem mulPoint_assoc {T : Over S} (x y z : T ⟶ Q) :
    mulPoint G H hn q hfib (mulPoint G H hn q hfib x y) z =
      mulPoint G H hn q hfib x (mulPoint G H hn q hfib y z) := by
  apply hom_ext_of_lift G q x
  intro V b a hb
  simp only [mulPoint_naturality, hb]
  apply hom_ext_of_lift G q (b ≫ y)
  intro W c a' hc
  simp only [mulPoint_naturality, hc, ← Category.assoc]
  apply hom_ext_of_lift G q ((c ≫ b) ≫ z)
  intro Z d a'' hd
  simp only [mulPoint_naturality, hd, ← Category.assoc]
  simp only [mulPoint_lift, mul_assoc]

theorem inv_mulPoint {T : Over S} (x : T ⟶ Q) :
    mulPoint G H hn q hfib (invPoint G H hn q hfib x) x = onePoint G q T := by
  apply hom_ext_of_lift G q x
  intro V b a hb
  rw [mulPoint_naturality, invPoint_naturality, hb, invPoint_lift,
    mulPoint_lift, inv_mul_cancel, onePoint_naturality, onePoint]

theorem mulPoint_inv {T : Over S} (x : T ⟶ Q) :
    mulPoint G H hn q hfib x (invPoint G H hn q hfib x) = onePoint G q T := by
  apply hom_ext_of_lift G q x
  intro V b a hb
  rw [mulPoint_naturality, invPoint_naturality, hb, invPoint_lift,
    mulPoint_lift, mul_inv_cancel, onePoint_naturality, onePoint]

/-- The actual quotient scheme has the descended group structure. -/
@[instance_reducible]
def groupObj : GrpObj Q where
  one := η[G.X] ≫ q
  mul := mulHom G H hn q hfib
  inv := invHom G H hn q hfib
  one_mul := by
    have hp : lift (onePoint G q (𝟙_ (Over S) ⊗ Q)) (snd _ _) =
        (η[G.X] ≫ q) ▷ Q := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_fst, whiskerRight_fst, onePoint, Hom.one_def, Category.assoc]
        exact congrArg (fun f => f ≫ η[G.X] ≫ q) (toUnit_unique _ _)
      · simp only [lift_snd, whiskerRight_snd]
    rw [← hp, leftUnitor_hom]
    exact one_mulPoint G H hn q hfib (snd _ _)
  mul_one := by
    have hp : lift (fst _ _) (onePoint G q (Q ⊗ 𝟙_ (Over S))) =
        Q ◁ (η[G.X] ≫ q) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_fst, whiskerLeft_fst]
      · simp only [lift_snd, whiskerLeft_snd, onePoint, Hom.one_def, Category.assoc]
        exact congrArg (fun f => f ≫ η[G.X] ≫ q) (toUnit_unique _ _)
    rw [← hp, rightUnitor_hom]
    exact mulPoint_one G H hn q hfib (fst _ _)
  mul_assoc := by
    let x := fst (Q ⊗ Q) Q ≫ fst Q Q
    let y := fst (Q ⊗ Q) Q ≫ snd Q Q
    let z := snd (Q ⊗ Q) Q
    have hp : lift x y = fst (Q ⊗ Q) Q := by
      dsimp [x, y]
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    have hl : lift (mulPoint G H hn q hfib x y) z = mulHom G H hn q hfib ▷ Q := by
      rw [mulPoint, hp]
      dsimp [z]
      rw [← lift_whiskerRight, lift_fst_snd, Category.id_comp]
    have ha : lift x (lift y z) = (α_ Q Q Q).hom := by
      dsimp [x, y, z]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_fst, associator_hom_fst]
      · apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, lift_snd_assoc, lift_fst, associator_hom_snd_fst]
        · simp only [Category.assoc, lift_snd, associator_hom_snd_snd]
    have e := mulPoint_assoc G H hn q hfib x y z
    change lift (mulPoint G H hn q hfib x y) z ≫ mulHom G H hn q hfib =
      lift x (lift y z ≫ mulHom G H hn q hfib) ≫ mulHom G H hn q hfib at e
    rw [hl, ← lift_whiskerLeft_assoc, ha] at e
    exact e
  left_inv := by
    simpa only [mulPoint, invPoint, onePoint, Category.id_comp,
      Hom.one_def, Category.assoc] using inv_mulPoint G H hn q hfib (𝟙 Q)
  right_inv := by
    simpa only [mulPoint, invPoint, onePoint, Category.id_comp,
      Hom.one_def, Category.assoc] using mulPoint_inv G H hn q hfib (𝟙 Q)

/-- The quotient with its actual descended structure. -/
abbrev groupScheme : GroupScheme S :=
  letI := groupObj G H hn q hfib
  Grp.mk Q

/-- The given scheme projection preserves unit and multiplication. -/
theorem isMonHom :
    letI := groupObj G H hn q hfib
    IsMonHom q := by
  let := groupObj G H hn q hfib
  exact ⟨rfl, (fac_mulHom G H hn q hfib).symm⟩

/-- The quotient projection as a group-scheme homomorphism. -/
def hom : G ⟶ groupScheme G H hn q hfib :=
  letI := groupObj G H hn q hfib
  letI : IsMonHom q := isMonHom G H hn q hfib
  Grp.homMk q

theorem comm [IsCommMonObj G.X] :
    letI := groupObj G H hn q hfib
    IsCommMonObj Q := by
    let := groupObj G H hn q hfib
    let : IsMonHom q := isMonHom G H hn q hfib
    refine ⟨?_⟩
    have := effectiveEpi_tensorHom G q
    have : Epi (q ⊗ₘ q) := Over.epi_of_epi_left (q ⊗ₘ q)
    apply (cancel_epi (q ⊗ₘ q)).mp
    rw [BraidedCategory.braiding_naturality_assoc, ← IsMonHom.mul_hom,
      IsCommMonObj.mul_comm_assoc]

end Descent

/-- Comparison with the canonical coequalizer in fppf sheaves. -/
theorem sheafQuotient {S : Scheme.{u}} {A : GroupScheme S} {X Q : Over S}
    (b : SchemeAction A X) (q : X ⟶ Q) [Etale q.left] [Surjective q.left]
    (hfree : ∀ (T : Over S) (x : T ⟶ X), Function.Injective (fun d => b.act d x))
    (hker : ∀ (T : Over S) (x y : T ⟶ X), x ≫ q = y ≫ q ↔ ∃ d, b.act d x = y) :
    IsFppfActionQuotient b ((schemeSheaf S).map q) := by
  obtain ⟨e, he⟩ := exists_iso_of_locallySurjective_of_same_kernel
    (F := b.quotientSheaf) b.quotientMap.hom q b.quotientMap_isLocallySurjective
    (isLocallySurjective_schemeYoneda_map q)
    (fun T x y => (b.quotientMap_eq_iff hfree x y).trans (hker T x y).symm)
  let i : (schemeSheaf S).obj Q ≅ b.quotientSheaf :=
    { hom := ObjectProperty.homMk e.hom
      inv := ObjectProperty.homMk e.inv
      hom_inv_id := Sheaf.hom_ext e.hom_inv_id
      inv_hom_id := Sheaf.hom_ext e.inv_hom_id }
  have hi : (schemeSheaf S).map q ≫ i.hom = b.quotientMap := Sheaf.hom_ext he
  obtain ⟨h, ⟨hc⟩⟩ := b.quotientMap_isFppfActionQuotient
  have hi' : b.quotientMap ≫ i.inv = (schemeSheaf S).map q := by
    rw [← hi, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨by rw [← hi', ← Category.assoc, ← Category.assoc, h],
    ⟨IsColimit.ofIsoColimit hc (Cofork.ext i.symm hi')⟩⟩

variable {k : Type u} [Field k] {G : CommGroupScheme (Spec (.of k))}

/-- Descend both the group structure and the canonical quotient sheaf along
an étale map with the exact translation fibres. -/
theorem ofProjection (L : DiscreteSubgroup k G) {Y : Over (Spec (.of k))}
    (q : G.X ⟶ Y) [Etale q.left] [Surjective q.left]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    (hf : ∀ (T : Over (Spec (.of k))) (x y : T ⟶ G.X),
      x ≫ q = y ≫ q ↔ ∃ d : T ⟶ L.D.X, (d ≫ L.incl.hom.hom) * x = y) :
    ∃ (Q : CommGroupScheme (Spec (.of k))) (π : G.toGrp ⟶ Q.toGrp),
      LocallyOfFiniteType Q.X.hom ∧ QuasiCompact Q.X.hom ∧ IsGroupQuotient L π := by
  let H := SubgroupFunctor.range L.incl
  have hn : H.IsNormal := by
    intro T g x _ hx
    rwa [mul_comm g x, mul_inv_cancel_right]
  have hfib : ∀ (T : Over (Spec (.of k))) (x y : T ⟶ G.X),
      x ≫ q = y ≫ q ↔ x⁻¹ * y ∈ H.carrier T := by
    intro T x y
    rw [hf, SubgroupFunctor.mem_range]
    exact exists_congr fun d => by rw [mul_comm _ x, eq_inv_mul_iff_mul_eq]
  let Q : CommGroupScheme (Spec (.of k)) :=
    { Descent.groupScheme G.toGrp H hn q hfib with comm := Descent.comm G.toGrp H hn q hfib }
  refine ⟨Q, Descent.hom G.toGrp H hn q hfib, ‹LocallyOfFiniteType Y.hom›,
    ‹QuasiCompact Y.hom›, ?_⟩
  let a : SchemeAction G.toGrp G.X := ModObj.regular G.X
  apply sheafQuotient (a.restrict L.incl) q
  · intro T x d e he
    simp only [SchemeAction.restrict_act] at he
    have := L.mono
    change (d ≫ L.incl.hom.hom) * x = (e ≫ L.incl.hom.hom) * x at he
    exact (cancel_mono L.incl.hom.hom).mp (mul_right_cancel he)
  · intro T x y
    simp only [SchemeAction.restrict_act]
    exact hf T x y

end Langlands.Ngo.Counting.LatticeQuotient
