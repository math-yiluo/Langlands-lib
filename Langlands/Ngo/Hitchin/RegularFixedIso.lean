import Langlands.Ngo.Hitchin.ComponentFixedMap
import Langlands.Ngo.Hitchin.NormOverlap
import Langlands.GroupScheme.SubgroupFunctor.EtaleComparison
import Langlands.GroupScheme.Torus.IsomorphismLocus

/-! # Invertibility of a chart map to the fixed torus over the regular locus -/

noncomputable section
universe u v w d e f
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open MarkedModification

section Characters
variable {I : Type w} [Fintype I] {L : Type d} {M : Type u} [AddCommGroup M]
  {N : Type e} [AddCommGroup N] (R : RootDatum L M N) (b : Module.Basis I ℤ N)
  {Γ : Type f} [CommGroup Γ]

/-- The homomorphism on the character lattice with prescribed values on the
dual basis of a basis of cocharacters. -/
def dualBasisHom (u : I → Γ) : Multiplicative M →* Γ where
  toFun m := ∏ i, u i ^ (R.toPerfPair (Multiplicative.toAdd m) (b i))
  map_one' := by simp
  map_mul' m m' := by
    simp only [toAdd_mul, map_add, LinearMap.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem dualBasisHom_coord (u : I → Γ) (i : I) :
    dualBasisHom R b u (Multiplicative.ofAdd (R.toPerfPair.symm (b.coord i))) = u i := by
  classical
  change ∏ j, u j ^ (R.toPerfPair (R.toPerfPair.symm (b.coord i)) (b j)) = u i
  simp only [LinearEquiv.apply_symm_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Homomorphisms on the character lattice agree once they agree on the dual
basis of a basis of cocharacters. -/
theorem dualBasis_hom_ext {φ ψ : Multiplicative M →* Γ}
    (h : ∀ i, φ (Multiplicative.ofAdd (R.toPerfPair.symm (b.coord i))) =
      ψ (Multiplicative.ofAdd (R.toPerfPair.symm (b.coord i)))) : φ = ψ := by
  classical
  apply MonoidHom.ext
  intro m
  let c := b.dualBasis.map R.toPerfPair.symm
  have hc (i : I) : c i = R.toPerfPair.symm (b.coord i) := by
    simp [c, Module.Basis.map_apply]
  rw [← ofAdd_toAdd m, ← c.sum_repr (Multiplicative.toAdd m), ofAdd_sum, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofAdd_zsmul, map_zpow, map_zpow, hc, h]

end Characters

namespace UnitRestriction

section Fixed
variable {Y Z : Scheme.{u}} {p : Z ⟶ Y} {J K : CommGroupScheme Y}
  {G : Type v} [Group G] {I : Type w} [Fintype I] {N : Type e} [AddCommGroup N]
  (E : UnitRestriction p J) (σ : G →* Aut (Over.mk p))
  (U₀ : PowerCoordinates J K I) (b : Module.Basis I ℤ N) (ρ : Representation ℤ G N)

/-- Restricting a test restricts the values on the restricted sheet. -/
theorem sheetValue_restrict {U V : Over Y} (t : U ⟶ V) {l : V.left ⟶ Z} (hl : l ≫ p = V.hom)
    {m : U.left ⟶ Z} (hm : m ≫ p = U.hom) (he : m = t.left ≫ l) (y : V ⟶ J.X) :
    E.sheetValue (sheet hm) (t ≫ y) =
      Units.map t.left.appTop.hom.toMonoidHom (E.sheetValue (sheet hl) y) := by
  subst he
  have h := E.deckValue_restrict (1 : Unit →* Aut (Over.mk p)) hl t 1 y
  simp only [deckSheet_one] at h
  exact h

/-- The sheet of a lift composed with a deck translation is the translated
sheet of the lift. -/
theorem deckSheet_eq_sheet {V : Over Y} {l : V.left ⟶ Z} (hl : l ≫ p = V.hom) (g : G)
    {m : V.left ⟶ Z} (hm : m ≫ p = V.hom) (he : m = l ≫ (σ g).asIso.hom.left) :
    deckSheet σ hm g = sheet hl := by
  have h := congrArg (fun x : Aut (Over.mk p) => x.asIso.hom.left) (map_mul σ g⁻¹ g)
  simp only [inv_mul_cancel, map_one, Aut.one_asIso, Iso.refl_hom, Over.id_left,
    Aut.mul_asIso, Iso.trans_hom, Over.comp_left] at h
  apply pullback.hom_ext
  · rw [deckSheet_fst, sheet_fst]
  · rw [deckSheet_snd, sheet_snd, he, Category.assoc, ← h]
    exact Category.comp_id l

/-- On a lift, each coordinate of a translate under the induced action is a
product of powers of the coordinates on the translated sheet. -/
theorem sheetValue_inducedAction {V : Over Y} {l : V.left ⟶ Z} (hl : l ≫ p = V.hom)
    (z : V ⟶ K.X) (g : G) (i : I) :
    E.sheetValue (sheet hl) ((z ≫ (CommGroupScheme.groupHom
      (E.inducedAction σ U₀ b ρ g).asHom).hom.hom) ≫
        (CommGroupScheme.groupHom (U₀.proj i)).hom.hom) =
    ∏ j, E.sheetValue (deckSheet σ hl g) (z ≫ (CommGroupScheme.groupHom (U₀.proj j)).hom.hom) ^
      (b.repr (ρ g (b j)) i) := by
  rw [← comp_groupHom_comp]
  change E.sheetValue (sheet hl) (z ≫ (CommGroupScheme.groupHom
    (U₀.matrix b (ρ g) (E.deckAction σ g).asHom ≫ U₀.proj i)).hom.hom) = _
  rw [PowerCoordinates.matrix, PowerCoordinates.assemble, Preadditive.sum_comp,
    comp_groupHom_sum, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Category.assoc, Category.assoc, U₀.column_proj, comp_groupHom_comp, comp_groupHom_comp,
    comp_groupHom_zsmul, show (CommGroupScheme.groupHom (𝟙 J)).hom.hom = 𝟙 _ from rfl,
    Category.comp_id, map_zpow, E.sheetValue_deck]

/-- At a fixed point of the induced action, the coordinates on a translated
lift are determined by the coordinates on the lift. -/
theorem sheetValue_translate_of_fixed {V : Over Y} {l : V.left ⟶ Z} (hl : l ≫ p = V.hom)
    (g : G) {m : V.left ⟶ Z} (hm : m ≫ p = V.hom) (he : m = l ≫ (σ g).asIso.hom.left)
    (z : V ⟶ K.X)
    (hz : z ≫ (CommGroupScheme.groupHom (E.inducedAction σ U₀ b ρ g).asHom).hom.hom = z)
    (i : I) :
    E.sheetValue (sheet hm) (z ≫ (CommGroupScheme.groupHom (U₀.proj i)).hom.hom) =
      ∏ j, E.sheetValue (sheet hl) (z ≫ (CommGroupScheme.groupHom (U₀.proj j)).hom.hom) ^
        (b.repr (ρ g (b j)) i) := by
  have h := E.sheetValue_inducedAction σ U₀ b ρ hm z g i
  rw [hz, deckSheet_eq_sheet σ hl g hm he] at h
  exact h

/-- Over a test in an open above which the cover is étale with transitive deck
action, a fixed point of the induced action is determined by its coordinates
on one lift. -/
theorem fixed_ext {O : Y.Opens} [Etale (p ∣_ O)] (ht : DeckTransitive σ O) {V : Over Y}
    (hr : Set.range V.hom ⊆ (O : Set Y)) (l : V ⟶ Over.mk p) {w w' : V ⟶ K.X}
    (hw : ∀ g, w ≫ (CommGroupScheme.groupHom (E.inducedAction σ U₀ b ρ g).asHom).hom.hom = w)
    (hw' : ∀ g, w' ≫ (CommGroupScheme.groupHom (E.inducedAction σ U₀ b ρ g).asHom).hom.hom = w')
    (h : ∀ i, E.sheetValue (sheet (Over.w l)) (w ≫ (CommGroupScheme.groupHom (U₀.proj i)).hom.hom) =
      E.sheetValue (sheet (Over.w l)) (w' ≫ (CommGroupScheme.groupHom (U₀.proj i)).hom.hom)) :
    w = w' := by
  apply E.power_sheet_ext U₀
  intro W t l' i
  have hW : Set.range W.hom ⊆ (O : Set Y) := by
    rw [← Over.w t]
    rintro _ ⟨z, rfl⟩
    exact hr ⟨t.left z, rfl⟩
  apply (Gm.pointsEquiv Y W).symm.injective
  apply DeckTransitive.hom_ext hW (t ≫ l) l' ht
  intro U a g he
  apply (Gm.pointsEquiv Y U).injective
  rw [Gm.pointsEquiv_naturality, Gm.pointsEquiv_naturality, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]
  have hm : (a.left ≫ l'.left) ≫ p = U.hom := by
    rw [Category.assoc]
    exact (congrArg (a.left ≫ ·) (Over.w l')).trans (Over.w a)
  have hn : (a.left ≫ t.left ≫ l.left) ≫ p = U.hom := by
    rw [Category.assoc, Category.assoc]
    exact (congrArg (fun q => a.left ≫ t.left ≫ q) (Over.w l)).trans
      ((congrArg (a.left ≫ ·) (Over.w t)).trans (Over.w a))
  have hl : a.left ≫ l'.left = (a.left ≫ t.left ≫ l.left) ≫ (σ g).asIso.hom.left := by
    have := congrArg Over.Hom.left he
    simp only [Over.comp_left, Category.assoc] at this
    rw [this, Category.assoc, Category.assoc]
  have key (z : V ⟶ K.X)
      (hz : ∀ g, z ≫ (CommGroupScheme.groupHom (E.inducedAction σ U₀ b ρ g).asHom).hom.hom = z) :
      Units.map a.left.appTop.hom.toMonoidHom (E.sheetValue (sheet (Over.w l'))
        ((t ≫ z) ≫ (CommGroupScheme.groupHom (U₀.proj i)).hom.hom)) =
      ∏ j, Units.map (a ≫ t).left.appTop.hom.toMonoidHom (E.sheetValue (sheet (Over.w l))
        (z ≫ (CommGroupScheme.groupHom (U₀.proj j)).hom.hom)) ^ (b.repr (ρ g (b j)) i) := by
    refine (E.sheetValue_restrict a (Over.w l') hm rfl _).symm.trans ?_
    rw [show a ≫ (t ≫ z) ≫ (CommGroupScheme.groupHom (U₀.proj i)).hom.hom =
      (a ≫ t ≫ z) ≫ (CommGroupScheme.groupHom (U₀.proj i)).hom.hom by
        simp only [Category.assoc]]
    rw [E.sheetValue_translate_of_fixed σ U₀ b ρ hn g hm hl (a ≫ t ≫ z)
      (by rw [Category.assoc, Category.assoc, hz g])]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show (a ≫ t ≫ z) ≫ (CommGroupScheme.groupHom (U₀.proj j)).hom.hom =
      (a ≫ t) ≫ z ≫ (CommGroupScheme.groupHom (U₀.proj j)).hom.hom by
        simp only [Category.assoc]]
    rw [E.sheetValue_restrict (a ≫ t) (Over.w l) hn
      (by simp only [Over.comp_left, Category.assoc])]
  refine (key w hw).trans ((Finset.prod_congr rfl fun j _ => ?_).trans (key w' hw').symm)
  rw [h j]

end Fixed
end UnitRestriction

/-- Yoneda over a new base, with sections written on the original base. -/
private theorem isIso_of_points {V W : Scheme.{u}} {L R : GroupScheme V} (m : L ⟶ R)
    (c : W ⟶ V) (hm : ∀ Z : Over W,
      Function.Bijective (fun y : (Over.map c).obj Z ⟶ L.X => y ≫ m.hom.hom)) :
    IsIso ((GroupScheme.baseChange c).map m) := by
  suffices h : IsIso ((GroupScheme.baseChange c).map m).hom.hom by
    let i : (GroupScheme.baseChange c).obj L ≅ (GroupScheme.baseChange c).obj R :=
      Grp.mkIso' (asIso ((GroupScheme.baseChange c).map m).hom.hom)
    change IsIso i.hom
    infer_instance
  apply isIso_of_yoneda_map_bijective
  intro Z
  apply ((baseChangePointsEquiv c R Z).bijective.of_comp_iff' _).mp
  have eq : (fun y : Z ⟶ ((GroupScheme.baseChange c).obj L).X =>
      baseChangePointsEquiv c R Z (y ≫ ((GroupScheme.baseChange c).map m).hom.hom)) =
      (fun y => baseChangePointsEquiv c L Z y ≫ m.hom.hom) :=
    funext (baseChangePointsEquiv_comp c m Z)
  rw [Function.comp_def, eq]
  exact (hm Z).comp (baseChangePointsEquiv c L Z).bijective

/-- A homomorphism of commutative group schemes is invertible once its
underlying homomorphism of group schemes is. -/
private theorem isIso_of_groupHom {S : Scheme.{u}} {G H : CommGroupScheme S} (f : G ⟶ H)
    (h : IsIso (CommGroupScheme.groupHom f)) : IsIso f :=
  ⟨⟨Additive.ofMul (inv (CommGroupScheme.groupHom f)),
    congrArg Additive.ofMul (IsIso.hom_inv_id (CommGroupScheme.groupHom f)),
    congrArg Additive.ofMul (IsIso.inv_hom_id (CommGroupScheme.groupHom f))⟩⟩

section Regular
open RegularTorusFrame

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {a : Parameter X C A}
  {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P π a).left)
  {L : Type d} {M : Type u} [AddCommGroup M] {N : Type e} [AddCommGroup N]
  {R : RootDatum L M N}
  {G : Type v} [Group G] [Fintype G] {I : Type f} [Fintype I]
  {J K W : CommGroupScheme (family X A).left} {J₀ : CommGroupScheme C.left}
  (σ : G →* Aut (Over.mk (ν ≫ (splitCameralCover X P π a).hom)))
  (E : UnitRestriction (ν ≫ (splitCameralCover X P π a).hom) J)
  (U₀ : PowerCoordinates J K I) (b : Module.Basis I ℤ N) (ρ : Representation ℤ G N)
  (T₀ : RegularTorusChart rs π P J₀ M) (Q : PowerCoordinates K W G)
  (j : centralizer X J₀ a ⟶ Q.fixedGroup (E.inducedAction σ U₀ b ρ))

local notation "p" => ν ≫ Over.hom (splitCameralCover X P π a)

namespace UnitRestriction

/-- Over a regular test with a lift to the cover, a homomorphism into the
fixed group whose composite with the inclusion is a chart map is bijective on
points. -/
theorem bijective_of_chartMap [Etale (p ∣_ regularOpen X rs a)]
    (ht : DeckTransitive σ (regularOpen X rs a))
    (hc : E.IsChartMap (R := R) ν U₀ b T₀ (j ≫ Q.fixedInclusion (E.inducedAction σ U₀ b ρ)))
    {V : Over (family X A).left} (hr : Set.range V.hom ⊆ (regularOpen X rs a : Set _))
    (l : V ⟶ Over.mk p) :
    Function.Bijective
      (fun y : V ⟶ (centralizer X J₀ a).X => y ≫ (CommGroupScheme.groupHom j).hom.hom) := by
  let d := E.inducedAction σ U₀ b ρ
  let inc := Q.fixedInclusion d
  have : Mono (CommGroupScheme.groupHom inc).hom.hom :=
    inferInstanceAs (Mono (kernelι (CommGroupScheme.groupHom (Q.coboundary d))).hom.hom)
  constructor
  · intro y y' hy
    apply (T₀.chart X a V (ofLift ν hr l)).injective
    apply dualBasis_hom_ext R b
    intro i
    rw [← hc hr l y i, ← hc hr l y' i, comp_groupHom_comp, comp_groupHom_comp]
    exact congrArg (fun x => E.sheetValue (sheet (Over.w l))
      ((x ≫ (CommGroupScheme.groupHom inc).hom.hom) ≫
        (CommGroupScheme.groupHom (U₀.proj i)).hom.hom)) hy
  · intro w
    let w₀ := w ≫ (CommGroupScheme.groupHom inc).hom.hom
    have hw₀ := (Q.fixed_points d w₀).mp ⟨w, rfl⟩
    let u := fun i => E.sheetValue (sheet (Over.w l))
      (w₀ ≫ (CommGroupScheme.groupHom (U₀.proj i)).hom.hom)
    let y := (T₀.chart X a V (ofLift ν hr l)).symm (dualBasisHom R b u)
    refine ⟨y, ?_⟩
    apply (cancel_mono (CommGroupScheme.groupHom inc).hom.hom).mp
    change (y ≫ (CommGroupScheme.groupHom j).hom.hom) ≫ (CommGroupScheme.groupHom inc).hom.hom = w₀
    rw [← comp_groupHom_comp]
    apply E.fixed_ext σ U₀ b ρ ht hr l
    · exact (Q.fixed_points d _).mp
        ⟨y ≫ (CommGroupScheme.groupHom j).hom.hom, (comp_groupHom_comp _ _ _).symm⟩
    · exact hw₀
    · intro i
      rw [hc hr l y i]
      simp only [y, u, MulEquiv.apply_symm_apply, dualBasisHom_coord]

/-- A homomorphism into the fixed group whose composite with the inclusion is
a chart map becomes invertible over the regular open, when the cover is étale
and surjective there with transitive deck action. -/
theorem isIso_of_chartMap [Etale (p ∣_ regularOpen X rs a)]
    [Surjective (p ∣_ regularOpen X rs a)]
    (ht : DeckTransitive σ (regularOpen X rs a))
    (hc : E.IsChartMap (R := R) ν U₀ b T₀ (j ≫ Q.fixedInclusion (E.inducedAction σ U₀ b ρ))) :
    IsIso ((CommGroupScheme.baseChange (regularOpen X rs a).ι).map j) := by
  let O := regularOpen X rs a
  let f := p ∣_ O
  apply isIso_of_groupHom
  change IsIso ((GroupScheme.baseChange O.ι).map (CommGroupScheme.groupHom j))
  let 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) O.toScheme :=
    .mkOfCovers PUnit (fun _ => (p ⁻¹ᵁ O).toScheme) (fun _ => f)
      (fun x => ⟨⟨⟩, f.surjective x⟩) (fun _ => inferInstance)
  apply isIso_of_baseChange_etaleCover 𝒰
  intro _
  apply (TorusIsomorphismLocus.isIso_comp_baseChange_iff O.ι f _).mp
  apply isIso_of_points
  intro V
  have hr : Set.range ((Over.map (f ≫ O.ι)).obj V).hom ⊆ (O : Set _) := by
    rintro _ ⟨z, rfl⟩
    exact inOpen ((Over.map f).obj V) ⟨z, rfl⟩
  let l : (Over.map (f ≫ O.ι)).obj V ⟶ Over.mk p :=
    Over.homMk (V.hom ≫ (p ⁻¹ᵁ O).ι) (by
      simp only [Over.mk_hom, Over.map_obj_hom, Category.assoc, f, morphismRestrict_ι])
  exact E.bijective_of_chartMap ν σ U₀ b ρ T₀ Q j ht hc hr l

end UnitRestriction
end Regular

namespace SplitComponent
open Langlands.AlgebraicGeometry

attribute [local instance] noeth

variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
  {D : Type w} [Group D] {Λ : Type e} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  {R : RootDatum Λ M N} (δ : D →* R.Aut)
  {π : T ⟶ C} {F : DeckSections P H (weylAction δ)} {α : SchemeAction H T} {hπ : α.IsInvariant π}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {L : Subgroup (SemidirectProduct R.weylGroup D (weylAction δ)) ×
       Subgroup (SemidirectProduct R.weylGroup D (weylAction δ))}
  (A : SplitComponent X π F α hπ a t r L)
  {I : Type d} [Fintype I] [Fintype L.2]
  {J K V : CommGroupScheme (family X (Over.mk s)).left}
  (E : UnitRestriction A.projection.left J) (U : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (Q : PowerCoordinates K V L.2)

/-- On the marked component of the normalized split cameral cover of a curve,
a homomorphism into the fixed torus whose composite with the inclusion is a
chart map becomes invertible over the regular open. -/
theorem isIso_regular_of_chartMap [PerfectField k] [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom] [IsFinite π.left] [IsFinite P.hom]
    {rs : C.left.Opens} [Etale (π.left ∣_ rs)] [Etale P.hom]
    [IsNoetherian (splitCameralCover X P π a).left]
    {J₀ : CommGroupScheme C.left} (T₀ : RegularTorusChart rs π P J₀ M)
    (hα : SimplyTransitiveOver X rs π α) (hF : F.IsSplitting)
    (ht : Set.range (t ≫ π.left) ⊆ rs)
    (j : centralizer X J₀ a ⟶ Q.fixedGroup (A.fixedAction δ E U b))
    (hc : E.IsChartMap (R := R) A.toSplit U b T₀ (j ≫ Q.fixedInclusion (A.fixedAction δ E U b))) :
    IsIso ((CommGroupScheme.baseChange (regularOpen X rs a).ι).map j) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : Etale ((A.toSplit ≫ (splitCameralCover X P π a).hom) ∣_ regularOpen X rs a) :=
    A.etale rs
  have hs : Surjective A.projection.left := (A.curve ht).onto
  have : Surjective ((A.toSplit ≫ (splitCameralCover X P π a).hom) ∣_ regularOpen X rs a) :=
    IsZariskiLocalAtTarget.restrict (P := @Surjective) hs _
  have hd : DeckTransitive A.deck (regularOpen X rs a) :=
    fun Ω _ _ y z he hu => (A.torsor hα hF Ω y z he hu).exists
  exact E.isIso_of_chartMap A.toSplit A.deck U b
    ((cameralRepresentation δ).comp L.2.subtype) T₀ Q j hd hc

/-- On the marked component of the normalized split cameral cover of a curve, the
isomorphism over the regular open given by a chart map `j` into the fixed torus: the
base change of `j` along the inclusion of `regularOpen X rs a`, invertible by
`SplitComponent.isIso_regular_of_chartMap`. -/
noncomputable def regularFixedIso [PerfectField k] [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom] [IsFinite π.left] [IsFinite P.hom]
    {rs : C.left.Opens} [Etale (π.left ∣_ rs)] [Etale P.hom]
    [IsNoetherian (splitCameralCover X P π a).left]
    {J₀ : CommGroupScheme C.left} (T₀ : RegularTorusChart rs π P J₀ M)
    (hα : SimplyTransitiveOver X rs π α) (hF : F.IsSplitting)
    (ht : Set.range (t ≫ π.left) ⊆ rs)
    (j : centralizer X J₀ a ⟶ Q.fixedGroup (A.fixedAction δ E U b))
    (hc : E.IsChartMap (R := R) A.toSplit U b T₀ (j ≫ Q.fixedInclusion (A.fixedAction δ E U b))) :
    (CommGroupScheme.baseChange (regularOpen X rs a).ι).obj (centralizer X J₀ a) ≅
      (CommGroupScheme.baseChange (regularOpen X rs a).ι).obj
        (Q.fixedGroup (A.fixedAction δ E U b)) :=
  @asIso _ _ _ _ ((CommGroupScheme.baseChange (regularOpen X rs a).ι).map j)
    (A.isIso_regular_of_chartMap δ E U b Q T₀ hα hF ht j hc)

/-- The isomorphism `SplitComponent.regularFixedIso` is the base change of `j`. -/
@[simp] theorem regularFixedIso_hom [PerfectField k] [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [GeometricallyConnected X.hom] [IsFinite π.left] [IsFinite P.hom]
    {rs : C.left.Opens} [Etale (π.left ∣_ rs)] [Etale P.hom]
    [IsNoetherian (splitCameralCover X P π a).left]
    {J₀ : CommGroupScheme C.left} (T₀ : RegularTorusChart rs π P J₀ M)
    (hα : SimplyTransitiveOver X rs π α) (hF : F.IsSplitting)
    (ht : Set.range (t ≫ π.left) ⊆ rs)
    (j : centralizer X J₀ a ⟶ Q.fixedGroup (A.fixedAction δ E U b))
    (hc : E.IsChartMap (R := R) A.toSplit U b T₀ (j ≫ Q.fixedInclusion (A.fixedAction δ E U b))) :
    (A.regularFixedIso δ E U b Q T₀ hα hF ht j hc).hom =
      (CommGroupScheme.baseChange (regularOpen X rs a).ι).map j :=
  rfl

end SplitComponent
end Langlands.Ngo.Hitchin
