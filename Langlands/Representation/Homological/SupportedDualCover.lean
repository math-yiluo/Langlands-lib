import Langlands.HarmonicAnalysis.GroupAction
import Langlands.Representation.Homological.SupportedDual
import Langlands.Representation.Category.ExactInclusion

/-! # Covering a coefficient support condition by two pieces -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
open CategoryTheory Opposite
universe u v

namespace Langlands.SmoothRep.SupportCondition

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A cut giving a uniform partition of the support of every coefficient.
The two pieces are allowed to overlap as support conditions. -/
structure Cover (S T U : SupportCondition G) where
  fst : ∀ s, S.Small s → U.Small s
  snd : ∀ s, T.Small s → U.Small s
  cut : Set G
  stabilizer : OpenSubgroup G
  left : ∀ (k : stabilizer) (g : G), (k : G)⁻¹ * g ∈ cut ↔ g ∈ cut
  right : ∀ (k : stabilizer) (g : G), g * (k : G) ∈ cut ↔ g ∈ cut
  inside : ∀ s, U.Small s → S.Small (s ∩ cut)
  outside : ∀ s, U.Small s → T.Small (s \ cut)

namespace Cover

variable {S T U : SupportCondition G}

open Langlands.HarmonicAnalysis.GroupAction (leftFunctions)

variable (K : OpenSubgroup G)

/-- Require both a support bound and uniform right invariance. -/
private def piece (S : SupportCondition G) : Subrepresentation (leftFunctions (G := G)) where
  toSubmodule := {
    carrier := {f | S.Small (Function.support f) ∧ ∀ (k : K) (g : G), f (g * k) = f g}
    zero_mem' := ⟨S.mono (fun _ h => (h rfl).elim) S.empty, fun _ _ => rfl⟩
    add_mem' := by
      intro f t hf ht
      exact ⟨S.mono (Function.support_add _ _) (S.union hf.1 ht.1), fun k g =>
        congrArg₂ (· + ·) (hf.2 k g) (ht.2 k g)⟩
    smul_mem' := by
      intro c f hf
      refine ⟨S.mono ?_ hf.1, fun k g => congrArg (c • ·) (hf.2 k g)⟩
      intro g hg he
      apply hg
      change c • f g = 0
      rw [he, smul_zero] }
  apply_mem_toSubmodule a f hf := by
    refine ⟨S.left a⁻¹ hf.1, fun k g => ?_⟩
    change f (a⁻¹ * (g * k)) = f (a⁻¹ * g)
    rw [← mul_assoc, hf.2]

variable (X : SmoothRep.{0,u,max u v} ℂ G) (l : U.obj X)

private def fullCoeff : X →ₗ[ℂ] (G → ℂ) where
  toFun x := coeff X (U.val X l) x
  map_add' x y := funext fun g => by simp [coeff]
  map_smul' c x := funext fun g => by simp [coeff]

/-- Pairs of a vector and a choice of first summand of its coefficient. -/
private def pairs (S T : SupportCondition G) :
    Subrepresentation (X.representation.prod (leftFunctions (G := G))) where
  toSubmodule := ((piece K S).toSubmodule.comap (LinearMap.snd ℂ X (G → ℂ))) ⊓
    ((piece K T).toSubmodule.comap
      ((fullCoeff X l).comp (LinearMap.fst ℂ X (G → ℂ)) - LinearMap.snd ℂ X (G → ℂ)))
  apply_mem_toSubmodule h p hp := by
    refine ⟨(piece K S).apply_mem_toSubmodule h hp.1, ?_⟩
    change (fullCoeff X l (X.representation h p.1) - leftFunctions h p.2) ∈ piece K T
    have he : fullCoeff X l (X.representation h p.1) = leftFunctions h (fullCoeff X l p.1) :=
      funext (coeff_left X (U.val X l) p.1 h)
    rw [he, ← map_sub]
    exact (piece K T).apply_mem_toSubmodule h hp.2

private def choices (S T : SupportCondition G) : SmoothRep.{0,u,max u v} ℂ G :=
  SmoothRep.of (V := smoothVectors (pairs K X l S T).toRepresentation)
    (smoothPart (pairs K X l S T).toRepresentation)
    (isSmooth_smoothPart (pairs K X l S T).toRepresentation)

private def projection (S T : SupportCondition G) : choices K X l S T ⟶ X := ofHom {
  toLinearMap := {
    toFun p := p.val.val.1
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  isIntertwining' _ := rfl }

variable (D : Cover S T U)

include D in
private theorem projection_surjective (hK : K ≤ D.stabilizer)
    (hl : ∀ k : K, X.representation.dual (k : G) (U.val X l) = U.val X l) :
    Function.Surjective (hom (projection K X l S T)) := by
  intro x
  let c := fullCoeff X l x
  let f := D.cut.indicator c
  have hc : ∀ (k : K) (g : G), c (g * k) = c g := by
    intro k g
    change coeff X (U.val X l) x (g * k) = coeff X (U.val X l) x g
    rw [← coeff_right, hl k]
  have hf : ∀ (k : K) (g : G), f (g * k) = f g := by
    intro k g
    have hi : g * (k : G) ∈ D.cut ↔ g ∈ D.cut := D.right ⟨k, hK k.property⟩ g
    by_cases hg : g ∈ D.cut
    · exact (Set.indicator_of_mem (hi.mpr hg) c).trans ((hc k g).trans (Set.indicator_of_mem hg c).symm)
    · exact (Set.indicator_of_notMem (hi.not.mpr hg) c).trans (Set.indicator_of_notMem hg c).symm
  have h₁ : f ∈ piece K S := by
    refine ⟨S.mono ?_ (D.inside _ (U.small X l x)), hf⟩
    intro g hg
    have hi : g ∈ D.cut := Classical.byContradiction fun h => hg (Set.indicator_of_notMem h c)
    exact ⟨fun h => hg ((Set.indicator_of_mem hi c).trans h), hi⟩
  have h₂ : c - f ∈ piece K T := by
    refine ⟨T.mono ?_ (D.outside _ (U.small X l x)), fun k g =>
      congrArg₂ (· - ·) (hc k g) (hf k g)⟩
    intro g hg
    change c g - D.cut.indicator c g ≠ 0 at hg
    have ho : g ∉ D.cut := fun h => hg (sub_eq_zero.mpr (Set.indicator_of_mem h c).symm)
    rw [Set.indicator_of_notMem ho, sub_zero] at hg
    exact ⟨hg, ho⟩
  let p : (pairs K X l S T).toSubmodule := ⟨(x, f), h₁, h₂⟩
  refine ⟨⟨p, ?_⟩, rfl⟩
  obtain ⟨L, hL⟩ := X.isSmooth x
  refine ⟨L ⊓ D.stabilizer, fun a => Subtype.ext (Prod.ext (hL ⟨a, a.property.1⟩) ?_)⟩
  apply funext
  intro g
  change D.cut.indicator c ((a : G)⁻¹ * g) = D.cut.indicator c g
  have he : c ((a : G)⁻¹ * g) = c g := by
    change coeff X (U.val X l) x ((a : G)⁻¹ * g) = coeff X (U.val X l) x g
    rw [← coeff_left, show X.representation (a : G) x = x from hL ⟨a, a.property.1⟩]
  have hi : (a : G)⁻¹ * g ∈ D.cut ↔ g ∈ D.cut := D.left ⟨a, a.property.2⟩ g
  by_cases hg : g ∈ D.cut
  · exact (Set.indicator_of_mem (hi.mpr hg) c).trans (he.trans (Set.indicator_of_mem hg c).symm)
  · exact (Set.indicator_of_notMem (hi.not.mpr hg) c).trans (Set.indicator_of_notMem hg c).symm

include D in
/-- On an ambient projective each functional is a sum of supported ones.
Projectivity makes the choice of pieces linear and left equivariant. -/
theorem split [Projective X] : ∃ (a : S.obj X) (b : T.obj X),
    S.val X a + T.val X b = U.val X l := by
  obtain ⟨L, hL⟩ := l.val.property
  let J := L ⊓ D.stabilizer
  have hj : ∀ k : J, X.representation.dual (k : G) (U.val X l) = U.val X l :=
    fun k => hL ⟨k, k.property.1⟩
  let π := projection J X l S T
  have : Epi π := (epi_iff_surjective _).mpr
    (D.projection_surjective J X l inf_le_right hj)
  let σ := Projective.factorThru (𝟙 X) π
  have e : σ ≫ π = 𝟙 X := Projective.factorThru_comp _ _
  let F : X →ₗ[ℂ] (G → ℂ) := {
    toFun x := (hom σ x).val.val.2
    map_add' x y := congrArg (fun z : choices J X l S T => z.val.val.2) (map_add (hom σ) x y)
    map_smul' c x := congrArg (fun z : choices J X l S T => z.val.val.2) (map_smul (hom σ) c x) }
  have hf (x : X) : F x ∈ piece J S := (hom σ x).val.property.1
  have ht (x : X) : fullCoeff X l x - F x ∈ piece J T := by
    have he : (hom σ x).val.val.1 = x := congrArg (fun a : X ⟶ X => hom a x) e
    have hp : fullCoeff X l (hom σ x).val.val.1 - F x ∈ piece J T := (hom σ x).val.property.2
    rw [he] at hp
    exact hp
  let a : Module.Dual ℂ X := {
    toFun x := F x 1
    map_add' x y := congrFun (map_add F x y) 1
    map_smul' c x := congrFun (map_smul F c x) 1 }
  have ha (x : X) : coeff X a x = F x := by
    ext g
    change (hom σ (X.representation g⁻¹ x)).val.val.2 1 = F x g
    rw [(hom σ).isIntertwining]
    change F x ((g⁻¹)⁻¹ * 1) = F x g
    rw [inv_inv, mul_one]
  have hs : a ∈ smoothVectors X.representation.dual := by
    refine ⟨J, fun k => LinearMap.ext fun x => ?_⟩
    change coeff X a x k = F x 1
    rw [ha]
    simpa only [one_mul] using (hf x).2 k 1
  have h₁ : (⟨a, hs⟩ : SmoothDual X.representation) ∈ S.space X := by
    intro x
    change S.Small (Function.support (coeff X a x))
    rw [ha]
    exact (hf x).1
  have hb : U.val X l - a ∈ smoothVectors X.representation.dual :=
    (smoothVectors X.representation.dual).sub_mem l.val.property hs
  have h₂ : (⟨U.val X l - a, hb⟩ : SmoothDual X.representation) ∈ T.space X := by
    intro x
    change T.Small (Function.support (fullCoeff X l x - coeff X a x))
    rw [ha]
    exact (ht x).1
  exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩, add_sub_cancel a (U.val X l)⟩

section Two

variable (S T) (A : SmoothRep.{0,u,v} ℂ G)

/-- The direct sum of the two spaces of supported forms. -/
def two : SmoothRep.{0,u,v} ℂ G :=
  SmoothRep.of (V := (S.obj A) × (T.obj A))
    ((S.obj A).representation.prod (T.obj A).representation) (by
      intro p
      obtain ⟨K, hK⟩ := (S.obj A).isSmooth p.1
      obtain ⟨L, hL⟩ := (T.obj A).isSmooth p.2
      exact ⟨K ⊓ L, fun k => Prod.ext (hK ⟨k, k.property.1⟩) (hL ⟨k, k.property.2⟩)⟩)

variable {A} {B : SmoothRep.{0,u,v} ℂ G}

def twoPull (a : A ⟶ B) : two S T B ⟶ two S T A := ofHom {
  toLinearMap := (hom (S.pull a)).toLinearMap.prodMap (hom (T.pull a)).toLinearMap
  isIntertwining' g := LinearMap.ext fun p => Prod.ext
    (Representation.IntertwiningMap.isIntertwining _ _ (hom (S.pull a)) g p.1)
    (Representation.IntertwiningMap.isIntertwining _ _ (hom (T.pull a)) g p.2) }

/-- The middle functor of the support sequence. -/
def middle : (SmoothRep.{0,u,v} ℂ G)ᵒᵖ ⥤ SmoothRep.{0,u,v} ℂ G where
  obj A := two S T A.unop
  map a := twoPull S T a.unop
  map_id _ := by rfl
  map_comp _ _ := by rfl

instance middle_additive : (middle.{u,v} S T).Additive where
  map_add {Y Z f g} := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun p => Prod.ext ?_ ?_)
    · exact S.ext Z.unop fun x => map_add (S.val Y.unop p.1) (hom f.unop x) (hom g.unop x)
    · exact T.ext Z.unop fun x => map_add (T.val Y.unop p.2) (hom f.unop x) (hom g.unop x)

/-- Componentwise invertibility suffices on the middle term. -/
theorem middle_isIso {Y Z : (SmoothRep.{0,u,v} ℂ G)ᵒᵖ} (a : Y ⟶ Z)
    [IsIso (S.dual.map a)] [IsIso (T.dual.map a)] : IsIso ((middle S T).map a) := by
  have hs := (mono_iff_injective (S.dual.map a)).mp inferInstance
  have ht := (mono_iff_injective (T.dual.map a)).mp inferInstance
  have : Mono ((middle S T).map a) := (mono_iff_injective _).mpr
    (fun _ _ e => Prod.ext (hs (congrArg Prod.fst e)) (ht (congrArg Prod.snd e)))
  have : Epi ((middle S T).map a) := by
    apply (epi_iff_surjective _).mpr
    intro p
    obtain ⟨x, hx⟩ := (epi_iff_surjective (S.dual.map a)).mp inferInstance p.1
    obtain ⟨y, hy⟩ := (epi_iff_surjective (T.dual.map a)).mp inferInstance p.2
    exact ⟨(x, y), Prod.ext hx hy⟩
  exact isIso_of_mono_of_epi _

end Two

variable {W : SupportCondition G} (H : ∀ s, W.Small s ↔ S.Small s ∧ T.Small s)

/-- The first arrow is the diagonal inclusion. -/
def diagonal : W.dual.{u,v} ⟶ middle.{u,v} S T where
  app Y := ofHom {
    toLinearMap := (hom ((inclusion (S := W) (T := S) (fun s h => ((H s).mp h).1)).app Y)).toLinearMap.prod
      (hom ((inclusion (S := W) (T := T) (fun s h => ((H s).mp h).2)).app Y)).toLinearMap
    isIntertwining' _ := rfl }
  naturality _ _ _ := by rfl

/-- The second arrow takes the difference in the common ambient space. -/
def difference : middle.{u,v} S T ⟶ U.dual.{u,v} where
  app Y := ofHom {
    toLinearMap := ((hom ((inclusion D.fst).app Y)).toLinearMap.comp
      (LinearMap.fst ℂ (S.obj Y.unop) (T.obj Y.unop))) -
      ((hom ((inclusion D.snd).app Y)).toLinearMap.comp
      (LinearMap.snd ℂ (S.obj Y.unop) (T.obj Y.unop)))
    isIntertwining' g := LinearMap.ext fun p =>
      (map_sub ((U.obj Y.unop).representation g)
        (hom ((inclusion D.fst).app Y) p.1) (hom ((inclusion D.snd).app Y) p.2)).symm }
  naturality Y Z a := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun p => ?_)
    exact U.ext Z.unop fun x => rfl

theorem zero (Y : (SmoothRep.{0,u,v} ℂ G)ᵒᵖ) :
    (diagonal H).app Y ≫ D.difference.app Y = 0 := by
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun y => ?_)
  exact U.ext Y.unop fun x => sub_self (W.val Y.unop y x)

/-- The natural complex of supported duals for a cover and its intersection. -/
def sequence : ShortComplex ((SmoothRep.{0,u,v} ℂ G)ᵒᵖ ⥤ SmoothRep.{0,u,v} ℂ G) :=
  ShortComplex.mk (diagonal H) D.difference (NatTrans.ext (funext (D.zero H)))

theorem diagonal_mono (Y : (SmoothRep.{0,u,v} ℂ G)ᵒᵖ) : Mono ((diagonal H).app Y) := by
  apply (mono_iff_injective _).mpr
  intro a b he
  exact W.ext Y.unop fun x => congrArg (fun p : two S T Y.unop => S.val Y.unop p.1 x) he

theorem difference_epi [Projective X] : Epi (D.difference.app (op X)) := by
  apply (epi_iff_surjective _).mpr
  intro t
  obtain ⟨a, b, e⟩ := D.split X t
  refine ⟨(a, -b), U.ext X fun x => ?_⟩
  change S.val X a x - -(T.val X b x) = U.val X t x
  rw [sub_neg_eq_add]
  exact DFunLike.congr_fun e x

/-- No projectivity is needed for exactness in the middle. -/
theorem exact (Y : (SmoothRep.{0,u,v} ℂ G)ᵒᵖ) :
    (ShortComplex.mk ((diagonal H).app Y) (D.difference.app Y) (D.zero H Y)).Exact := by
  apply (ShortComplex.exact_map_iff_of_faithful
    (ShortComplex.mk ((diagonal H).app Y) (D.difference.app Y) (D.zero H Y))
    (toRep ⋙ forget₂ (Rep.{v} ℂ G) (ModuleCat.{v} ℂ))).mp
  apply (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr
  change (hom ((diagonal H).app Y)).toLinearMap.range =
    (hom (D.difference.app Y)).toLinearMap.ker
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact congrArg (fun a : W.obj Y.unop ⟶ U.obj Y.unop => hom a x) (D.zero H Y)
  · intro p hp
    change hom (D.difference.app Y) p = 0 at hp
    have he : S.val Y.unop p.1 = T.val Y.unop p.2 := sub_eq_zero.mp
      (congrArg (U.val Y.unop) hp)
    have h : p.1.val ∈ W.space Y.unop := by
      intro x
      refine (H _).mpr ⟨S.small Y.unop p.1 x, ?_⟩
      change T.Small (Function.support (coeff Y.unop (S.val Y.unop p.1) x))
      rw [he]
      exact T.small Y.unop p.2 x
    exact ⟨⟨p.1.val, h⟩, Prod.ext rfl (T.ext Y.unop (DFunLike.congr_fun he))⟩

/-- The support sequence is short exact on projective representations. -/
theorem shortExact [Projective X] :
    (ShortComplex.mk ((diagonal H).app (op X)) (D.difference.app (op X))
      (D.zero H (op X))).ShortExact where
  exact := D.exact H (op X)
  mono_f := diagonal_mono H (op X)
  epi_g := D.difference_epi X

end Cover
end Langlands.SmoothRep.SupportCondition
