import Langlands.Endoscopy.Weighted.InducedCharacter
import Langlands.Endoscopy.Weighted.ConjugateToralChartProof
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.RepresentedSubgroup

/-! # The ordinary character of an induced regular parameter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open GroupScheme.StarActionIndependence LocalDuality GeometricLie Multiplicative
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace RootInduction
variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  (E : RootInduction ρ σ S M)

/-- Lift the change of endoscopic coordinates to an automorphism fixing the dual point. -/
private theorem lift_weyl {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ leviWeyl D S) :
    ∃ a : D.datum.Aut, a.weightEquiv = w ∧ dualAction D a E.κ = E.κ := by
  change w ∈ Subgroup.closure (D.datum.reflection '' S) at hw
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨i, hi, rfl⟩ := hw
    refine ⟨RootPairing.Equiv.reflection D.datum i,
      RootPairing.Equiv.reflection_weightEquiv _ i, ?_⟩
    apply MonoidHom.ext
    intro y
    change E.κ (ofAdd (D.datum.coreflection i y.toAdd)) = E.κ (ofAdd y.toAdd)
    rw [RootPairing.coreflection_apply, ofAdd_sub, ofAdd_zsmul, map_div, map_zpow,
      ((E.roots i).mp hi).2, one_zpow, div_one]
  | one => exact ⟨1, (RootPairing.Equiv.weightHom D.datum).map_one, rfl⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨a, rfl, ha⟩ := ha
    obtain ⟨b, rfl, hb⟩ := hb
    exact ⟨a * b, map_mul (RootPairing.Equiv.weightHom D.datum) a b, by rw [map_mul, MulAut.mul_apply, hb, ha]⟩
  | inv _ _ ha =>
    obtain ⟨a, rfl, ha⟩ := ha
    refine ⟨a⁻¹, map_inv (RootPairing.Equiv.weightHom D.datum) a, ?_⟩
    rw [map_inv]
    exact (MulEquiv.symm_apply_eq _).mpr ha.symm

private theorem kappa_eq (a : D.datum.Aut) (ha : dualAction D a E.κ = E.κ)
    {z y : D.Y} (h : ∀ x, D.datum.toLinearMap x z = D.datum.toLinearMap (a.weightEquiv x) y) :
    E.κ (ofAdd z) = E.κ (ofAdd y) := by
  have hz : z = a.coweightEquiv y := by
    apply D.datum.flip.toPerfPair.injective
    exact LinearMap.ext fun x => (h x).trans (a.toLinearMap_weightEquiv x y)
  rw [hz, ← dualAction_apply, ha]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π σ M} {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}

local notation "K" => SeparableClosure F
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "BG" => GroupScheme.baseChange (algebraBaseMap F K)

local instance affineExtension {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] : IsAffineHom ((BG).obj H).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd H.X.hom (algebraBaseMap F K)))

variable {X Y : ToralPoint D (SeparableClosure F)}

/-- Freeness in the Levi coordinates only requires the Levi Weyl order to be a unit. -/
private theorem free {k : Type u} [Field k] {H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] {p : SplitPinning H} (L : LeviCoordinates p D M)
    (hW : IsUnit (Nat.card p.rootDatum.weylGroup : k)) {Z : ToralPoint D k}
    (hX : ToralRegular Z)
    {a : D.X ≃ₗ[ℤ] D.X} (ha : a ∈ leviWeyl D M) (h : ∀ x, Z (a x) = Z x) : a = 1 := by
  have hm := Subgroup.mem_map_of_mem L.conjugate ha
  rw [L.weyl_image] at hm
  obtain ⟨w, hw⟩ := hm
  change w.val.weightEquiv = L.conjugate a at hw
  have hw1 : w = 1 := by
    apply weyl_eq_one_of_fixed p hW (L.unit_discriminant hX) w
    apply toralAlgHom_ext k
    intro χ
    obtain ⟨x, rfl⟩ := L.weight.surjective χ
    rw [AlgHom.comp_apply, toralAction_linear, L.coordinates_apply]
    change L.coordinates Z (toralLinear k (w.val.weightEquiv (L.weight x))) = _
    rw [hw, L.conjugate_apply, L.coordinates_apply, h]
  rw [hw1] at hw
  ext x
  apply L.weight.injective
  rw [← L.conjugate_apply, ← hw]
  rfl

private theorem compare (C : LocalLevi π σ M) (hX : ToralRegular X)
    (a b : D.X ≃ₗ[ℤ] D.X) (hab : a * b⁻¹ ∈ leviWeyl D M)
    (h : ∀ x, X (a x) = X (b x)) : a = b := by
  apply mul_inv_eq_one.mp
  apply free C.L C.weylM hX hab
  intro x
  exact (h (b.symm x)).trans (congrArg X (b.apply_symm_apply x))

variable {b : RegularParameter π ρ S}

private theorem chart_action (hx : toralOrbit S X = b.val) (hX : ToralRegular X)
    (A : U.OrdinaryChart (E.image b) X) (g : Gal(K/F)) :
    ∃ a : D.datum.Aut, dualAction D a E.κ = E.κ ∧
      ∀ x, characterLattice.galoisRepresentation F K A.T g (A.characters x) =
        A.characters (a.weightEquiv x) := by
  obtain ⟨⟨w, hw, hact⟩, hval⟩ := A.chart (conjugateToralChart _ _ _ _ _) g
  obtain ⟨v, hv, hvX⟩ := toralOrbit_eq_iff.mp ((b.property.2 g X hx).trans hx.symm)
  obtain ⟨a, ha, hk⟩ := E.lift_weyl hv
  let r := ρ (π.proj g)
  let s := σ (π.proj g)
  have he : v * r.weightEquiv = w * s.weightEquiv := by
    apply compare C hX
    · rw [mul_inv_rev, mul_assoc, ← mul_assoc r.weightEquiv]
      exact mul_mem (leviWeyl_mono E.subset hv) (mul_mem (E.weight_twist _) (inv_mem hw))
    · intro x
      have h := DFunLike.congr_fun hvX (v (r.weightEquiv x))
      change g (X (r.weightEquiv.symm (v.symm (v (r.weightEquiv x))))) = X (v (r.weightEquiv x)) at h
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
      have h' := hval x
      rw [hact] at h'
      exact h.symm.trans h'.symm
  refine ⟨a * r, ?_, fun x => ?_⟩
  · rw [map_mul, MulAut.mul_apply, show dualAction D r E.κ = E.κ from E.fixed _, hk]
  · change _ = A.characters ((a.weightEquiv * r.weightEquiv) x)
    rw [ha, he]
    apply A.characters.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun hact x

private theorem pairing_symm {d : RegularParameter π σ M} (A : U.OrdinaryChart d X)
    (x : D.X) (z : cocharacterLattice (baseChanged F K A.T)) :
    D.datum.toLinearMap x (A.cocharacters.symm z) = latticePairing _ (A.characters x) z := by
  rw [← A.pairing, LinearEquiv.apply_symm_apply]

private theorem exists_fixed (hx : toralOrbit S X = b.val) (hX : ToralRegular X)
    (A : U.OrdinaryChart (E.image b) X) :
    ∃ κ : fixedDual (torusAction F K A.T), ∀ z, κ.val (ofAdd z) =
      E.κ (ofAdd (A.cocharacters.symm z)) := by
  refine ⟨⟨E.κ.comp A.cocharacters.symm.toAddMonoidHom.toMultiplicative, ?_⟩, fun _ => rfl⟩
  intro g z
  obtain ⟨a, ha, h⟩ := E.chart_action hx hX A g⁻¹
  apply E.kappa_eq a ha (z := A.cocharacters.symm (torusAction F K A.T g z))
    (y := A.cocharacters.symm z)
  intro x
  rw [pairing_symm, pairing_symm, ← h]
  exact latticePairing_galoisRepresentation_right F K A.T g _ _

section Tangent
variable {k : Type u} [Field k] {G H J : GroupScheme (Spec (CommRingCat.of k))}

private theorem tangent_comp (f : G ⟶ H) (g : H ⟶ J) (t : lieKernel G k) :
    Lie.targetMap (f ≫ g) k t = Lie.targetMap g k (Lie.targetMap f k t) :=
  Subtype.ext (Category.assoc t.val f.hom.hom g.hom.hom).symm

private theorem tangent_id (t : lieKernel G k) : Lie.targetMap (𝟙 G) k t = t :=
  Subtype.ext (Category.comp_id t.val)

/-- Pull a toral tangent vector back through the conjugation square. -/
private theorem pull_tangent {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
    (c : T ≅ T') (j : T.toGrp ⟶ G) (i : T'.toGrp ⟶ G) (d : G ≅ G)
    (hc : CommGroupScheme.groupHom c.hom ≫ i = j ≫ d.hom)
    {t : lieKernel G k} {ξ : lieKernel T'.toGrp k}
    (hξ : Lie.targetMap i k ξ = Lie.targetMap d.hom k t) :
    ∃ z : lieKernel T.toGrp k, Lie.targetMap j k z = t ∧
      ∀ χ : characterLattice T', Lie.characterValue (c.hom ≫ χ) z.val =
        Lie.characterValue χ ξ.val := by
  let z := Lie.targetMap (CommGroupScheme.groupHom c.inv) k ξ
  have hz : Lie.targetMap (CommGroupScheme.groupHom c.hom) k z = ξ := by
    unfold z
    rw [← tangent_comp]
    change Lie.targetMap (CommGroupScheme.groupHom (c.inv ≫ c.hom)) k ξ = ξ
    rw [Iso.inv_hom_id]
    exact tangent_id ξ
  refine ⟨z, ?_, fun χ => ?_⟩
  · have h : Lie.targetMap d.hom k (Lie.targetMap j k z) = Lie.targetMap d.hom k t := by
      rw [← tangent_comp, ← hc, tangent_comp, hz, hξ]
    have h' := congrArg (Lie.targetMap d.inv k) h
    simpa only [← tangent_comp d.hom d.inv, Iso.hom_inv_id, tangent_id] using h'
  · rw [Lie.characterValue_comp]
    exact congrArg (Lie.characterValue χ) (congrArg Subtype.val hz)

end Tangent

variable {p : RegularParameter π σ M}

/-- Read the coordinates in any presentation of the same centralizer. -/
private theorem read_tangent (A : U.OrdinaryChart p X)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ C.M}
    {c : (BC).obj T ≅ (BC).obj C.P.torus} (hc : ConjugatesTori K j C.P.inclusion A.g c) :
    ∃ z : lieKernel ((BC).obj T).toGrp K,
      Lie.targetMap ((BG).map j) K z = Lie.kernelFieldExtension C.M (U.y p).toMul ∧
      ∀ x, X x = (Lie.characterValue (c.hom ≫ C.L.weight x) z.val : DualNumber K).snd := by
  let d := ((BG).obj C.M).innerIso (sectionOver K A.g)
  have ht : Lie.targetMap ((BG).map C.P.inclusion) K A.z.ξ =
      Lie.targetMap d.hom K (Lie.kernelFieldExtension C.M (U.y p).toMul) := by
    unfold d
    rw [← kernelBaseChangeEquiv_symm_adjoint_extend C.M A.g (U.y p), A.hg]
    apply (Lie.kernelBaseChangeEquiv F K C.M K).injective
    rw [MulEquiv.apply_symm_apply]
    exact Lie.kernelBaseChangeEquiv_target C.P.inclusion A.z.ξ
  obtain ⟨z, hz, he⟩ := pull_tangent c ((BG).map j) ((BG).map C.P.inclusion) d hc ht
  refine ⟨z, hz, fun x => ?_⟩
  rw [he, ← C.L.coordinates_apply X x, ← A.hz]
  exact A.z.tangent _

/-- The two conjugators give a normalizer of the pinned torus, with its action
on all characters determined by the composite of the two torus isomorphisms. -/
private theorem normalizer (B : U.OrdinaryChart p Y)
    {c : (BC).obj B.T ≅ (BC).obj C.P.torus} {g : Points K C.M}
    (hc : ConjugatesTori K B.j C.P.inclusion g c) :
    ∃ w ∈ leviWeyl D M, ∀ x, c.hom ≫ C.L.weight (w x) = B.characters x := by
  have hb : IsConjugatingPoint (C := (BC).obj B.T) (C' := (BC).obj C.P.torus)
      ((BG).map B.j) ((BG).map C.P.inclusion) (sectionOver K B.g) B.c := B.conj.symm
  have h : IsConjugatingPoint (C := (BC).obj B.T) (C' := (BC).obj C.P.torus)
      ((BG).map B.j) ((BG).map C.P.inclusion) (sectionOver K g) c := hc.symm
  obtain ⟨v, hv, hvχ⟩ := exists_weyl_of_isNormalizingPoint C.P.toSplitPinning
    (isNormalizingPoint_of_isConjugatingPoint C.P (hb.inv.mul h))
  have hm : v.weightEquiv ∈ (leviWeyl D M).map C.L.conjugate := by
    rw [C.L.weyl_image]
    exact ⟨⟨v, hv⟩, rfl⟩
  obtain ⟨w, hw, he⟩ := hm
  refine ⟨w, hw, fun x => ?_⟩
  rw [← C.L.conjugate_apply, he]
  change c.hom ≫ v.weightMap (C.L.weight x) = B.c.hom ≫ C.L.weight x
  rw [hvχ, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

private theorem chart_change (A : U.OrdinaryChart p X) (B : U.OrdinaryChart p Y)
    (f : B.T ≅ A.T) (hf : CommGroupScheme.groupHom f.hom ≫ A.j = B.j) :
    ∃ w ∈ leviWeyl D M, (∀ x, X (w x) = Y x) ∧
      ∀ x, (BC).map f.hom ≫ A.characters (w x) = B.characters x := by
  let c := (BC).mapIso f ≪≫ A.c
  have hc : ConjugatesTori K B.j C.P.inclusion A.g c := by
    let d := ((BG).obj C.M).innerIso (sectionOver K A.g)
    have h : CommGroupScheme.groupHom A.c.hom ≫ (BG).map C.P.inclusion =
        (BG).map A.j ≫ d.hom := A.conj
    change ((BG).map (CommGroupScheme.groupHom f.hom) ≫ CommGroupScheme.groupHom A.c.hom) ≫
      (BG).map C.P.inclusion = (BG).map B.j ≫ d.hom
    rw [Category.assoc, h, ← Category.assoc, ← Functor.map_comp, hf]
  obtain ⟨w, hw, he⟩ := normalizer B hc
  refine ⟨w, hw, ?_, fun x => ?_⟩
  · obtain ⟨z, hz, hX⟩ := read_tangent A hc
    obtain ⟨z', hz', hY⟩ := read_tangent B B.conj
    have heq : z = z' := by
      apply (Lie.kernelBaseChangeEquiv F K B.T.toGrp K).injective
      apply lieKernelTarget_injective B.j K B.hj.1
      rw [← Lie.kernelBaseChangeEquiv_target, ← Lie.kernelBaseChangeEquiv_target, hz, hz']
    intro x
    rw [hX, hY, heq, he]
    rfl
  · have h := he x
    change ((BC).map f.hom ≫ A.c.hom) ≫ C.L.weight (w x) = _ at h
    rw [Category.assoc] at h
    exact h

/-- For two representatives of the smaller orbit the normalizer action must
come from the smaller Weyl group. -/
private theorem kappa_change (hX : ToralRegular X) (hYX : toralOrbit S Y = toralOrbit S X)
    (A : U.OrdinaryChart p X) (B : U.OrdinaryChart p Y)
    (f : B.T ≅ A.T) (hf : CommGroupScheme.groupHom f.hom ≫ A.j = B.j)
    (z : cocharacterLattice (baseChanged F K B.T)) :
    E.κ (ofAdd (B.cocharacters.symm z)) =
      E.κ (ofAdd (A.cocharacters.symm (z ≫ (BC).map f.hom))) := by
  obtain ⟨w, hw, hXY, he⟩ := chart_change A B f hf
  obtain ⟨v, hv, hvX⟩ := toralOrbit_eq_iff.mp hYX
  have hwv : w = v := by
    apply compare C hX w v (mul_mem hw (inv_mem (leviWeyl_mono E.subset hv)))
    intro x
    have h := DFunLike.congr_fun hvX (v x)
    change Y (v.symm (v x)) = X (v x) at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact (hXY x).trans h
  obtain ⟨a, ha, hk⟩ := E.lift_weyl (show w ∈ leviWeyl D S from hwv.symm ▸ hv)
  apply E.kappa_eq a hk
  intro x
  rw [ha, pairing_symm, pairing_symm, ← he, latticePairing_apply, latticePairing_apply,
    Category.assoc]

open StableOrbit

/-- The transporter cocycle takes the same values in the two presentations
of the rational centralizer. -/
private theorem map_invariant (A : U.OrdinaryChart p X) (B : U.OrdinaryChart p Y)
    (f : B.T ⟶ A.T) (hf : CommGroupScheme.groupHom f ≫ A.j = B.j)
    (c : (U.family.data p).C) :
    torusH1Map F K f (classInvariant K C.M (U.y p) B.j B.hj (U.orbit p).A c) =
      classInvariant K C.M (U.y p) A.j A.hj (U.orbit p).A c := by
  have he (t : isotropy (Points K C.M) (extend K C.M (U.y p))) :
      affinePointsTarget B.T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
        (centralizerEquiv K C.M (U.y p) B.j B.hj t) =
          centralizerEquiv K C.M (U.y p) A.j A.hj t := by
    let eA := centralizerEquiv K C.M (U.y p) A.j A.hj
    let eB := centralizerEquiv K C.M (U.y p) B.j B.hj
    apply eA.symm.injective
    change eA.symm _ = eA.symm (eA t)
    rw [MulEquiv.symm_apply_apply]
    apply Subtype.ext
    change ((eB t) ≫ (CommGroupScheme.groupHom f).hom.hom) ≫ A.j.hom.hom = t.val
    rw [Category.assoc, ← Grp.comp_hom_hom, hf]
    exact congrArg Subtype.val (eB.symm_apply_apply t)
  apply Subtype.ext
  let z := transporterCocycle _ _ ((U.orbit p).A.repr c)
  exact congrArg (Quotient.mk _) (Subtype.ext (funext fun g => he (z.val g)))

private theorem character_eq (A : U.OrdinaryChart p X) (B : U.OrdinaryChart p Y)
    (f : B.T ⟶ A.T) (hf : CommGroupScheme.groupHom f ≫ A.j = B.j)
    (κ : fixedDual (torusAction F K A.T)) (κB : fixedDual (torusAction F K B.T))
    (hp : IsDualPullback F K f κB κ) : A.character κ = B.character κB := by
  have hi : IsDualPullback F K f κB⁻¹ κ⁻¹ := fun z => congrArg Inv.inv (hp z)
  funext c
  unfold LocalLieFamily.OrdinaryChart.character
  rw [classWeight_eq, classWeight_eq, ← map_invariant A B f hf c]
  symm
  exact congrArg Units.val (torusCupDescent F K B.T A.T B.hm.1 A.hm.1 f κB⁻¹ κ⁻¹ hi _ _ _
    ((B.hd _ _ _).mp rfl) ((A.hd _ _ _).mp rfl))

private theorem evaluates (hX : ToralRegular X) (hYX : toralOrbit S Y = toralOrbit S X)
    (A : U.OrdinaryChart p X) (B : U.OrdinaryChart p Y)
    (κ : fixedDual (torusAction F K A.T))
    (hκ : ∀ z, κ.val (ofAdd z) = E.κ (ofAdd (A.cocharacters.symm z))) :
    B.Evaluates (A.character κ) E.inverseValue := by
  let f : B.T ≅ A.T := CommGroupScheme.isoOfGroupIso (B.hj.isoOfIsRepresentedBy A.hj)
  have hf : CommGroupScheme.groupHom f.hom ≫ A.j = B.j := B.hj.isoOfIsRepresentedBy_hom_comp A.hj
  obtain ⟨_, ⟨hp, -⟩, -⟩ := (torusDuality F K B.T B.hm.1).2 A.T A.hm.1 f.hom
  obtain ⟨κB, hκB, -⟩ := hp κ
  refine ⟨κB, character_eq A B f.hom hf κ κB hκB, fun y => ?_⟩
  have h := E.kappa_change hX hYX A B f hf (B.cocharacters y)
  rw [LinearEquiv.symm_apply_apply, ← hκ, ← hκB] at h
  change ((κB.val (ofAdd (B.cocharacters y)))⁻¹ : ℂˣ).val = ((E.κ (ofAdd y))⁻¹ : ℂˣ).val
  rw [h]

end RootInduction

attribute [local instance] RootInduction.affineExtension

/-- The induced parameter defines a unique character on rational classes, with the
prescribed evaluation in every ordinary chart over its endoscopic orbit. -/
theorem inducedCharacter {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π σ M} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (E : RootInduction ρ σ S M) (U : LocalLieFamily C e) : InducedCharacterStatement E U := by
  intro _ b
  obtain ⟨X, hx, hX⟩ := b.property.1
  have hw := weylUnitCentralizer _ C.P.toSplitPinning
  obtain ⟨A⟩ := LocalLieFamily.OrdinaryChart.nonempty U hw _ X (E.projects b X hx)
  obtain ⟨κ, hκ⟩ := E.exists_fixed hx hX A
  have h : E.IsCharacter U b (A.character κ) := by
    intro Y hy
    exact ⟨LocalLieFamily.OrdinaryChart.nonempty U hw _ Y (E.projects b Y hy),
      fun B => E.evaluates hX (hy.trans hx.symm) A B κ hκ⟩
  exact ⟨_, h, fun _ h' => h'.unique h⟩

end Langlands.Endoscopy.Weighted
