import Langlands.Representation.Compact.SmoothMaschke
import Langlands.Representation.Parahoric.Coefficients.Functors
import Mathlib.CategoryTheory.Adjunction.Basic

/-! # Right adjunction over fields of invertible pro-order -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric.Coefficients

open CategoryTheory SmoothRep Compact
universe u v

variable {k : Type v} [Field k] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]

open _root_.Representation.IntertwiningMap in
theorem extend_map (hG : InvertibleProOrder k G) {X Y Z : S k G} (i : X ⟶ Y) (hi : Function.Injective (hom i)) (a : X ⟶ Z) :
    ∃ b : Y ⟶ Z, ∀ x, hom b (hom i x) = hom a x := by
  let : IsSemisimpleModule (MonoidAlgebra k G) Y.representation.asModule :=
    SmoothMaschke.isSemisimpleModule hG Y.representation Y.isSmooth
  obtain ⟨b,hb⟩ := IsSemisimpleModule.extension_property (equivLinearMapAsModule _ _ (hom i))
    hi (equivLinearMapAsModule _ _ (hom a))
  exact ⟨ofHom ((equivLinearMapAsModule _ _).symm b), fun x => LinearMap.congr_fun hb x⟩

open _root_.Representation.IntertwiningMap in
theorem lift_map (hG : InvertibleProOrder k G) {X Y Z : S k G} (p : Y ⟶ Z) (hp : Function.Surjective (hom p)) (a : X ⟶ Z) :
    ∃ b : X ⟶ Y, ∀ x, hom p (hom b x) = hom a x := by
  let : IsSemisimpleModule (MonoidAlgebra k G) Y.representation.asModule :=
    SmoothMaschke.isSemisimpleModule hG Y.representation Y.isSmooth
  obtain ⟨b,hb⟩ := IsSemisimpleModule.lifting_property (equivLinearMapAsModule _ _ (hom p))
    hp (equivLinearMapAsModule _ _ (hom a))
  exact ⟨ofHom ((equivLinearMapAsModule _ _).symm b), fun x => LinearMap.congr_fun hb x⟩

variable [T2Space G] [TotallyDisconnectedSpace G]
variable {L : Type u} [Group L] [TopologicalSpace L] {ι : L →* G}
  (D : Pair ι) (hG : InvertibleProOrder k G)
  {N : S k G} {M : S k L}

variable [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
  (hL : InvertibleProOrder k L)

include hL in
private theorem exists_transpose (a : (res D hG).obj N ⟶ M) :
    ∃ b : N ⟶ (ind D hG).obj M, ∀ x g, ev ι M g (hom b x).val =
      hom a (hom (project D hG N) (N.representation g x)) := by
  obtain ⟨c,hc⟩ := extend_map hL (SmoothRep.imageι (op D hG N)) (Submodule.injective_subtype _) a
  refine ⟨coeff c ≫ onto (standard D hG) M, fun x g => ?_⟩
  change ev ι M g (hom ((standard D hG).app M) (hom (coeff c) x)) = _
  rw [standard_natural D hG]
  let z := hom (project D hG N) (N.representation g x)
  change hom c (N.representation 1 z.val) = hom a z
  rw [map_one, Module.End.one_apply]
  exact hc z

/-- Frobenius map after projection to the ordered image. -/
def transpose (a : (res D hG).obj N ⟶ M) : N ⟶ (ind D hG).obj M := (exists_transpose D hG hL a).choose

theorem transpose_apply (a : (res D hG).obj N ⟶ M) (x : N) (g : G) :
    ev ι M g (hom (transpose D hG hL a) x).val = hom a (hom (project D hG N) (N.representation g x)) :=
  (exists_transpose D hG hL a).choose_spec x g

theorem transpose_one (a : (res D hG).obj N ⟶ M) (x : N) :
    ev ι M 1 (hom (transpose D hG hL a) x).val = hom a (hom (project D hG N) x) := by
  rw [transpose_apply, map_one, Module.End.one_apply]

theorem transpose_bijective (N : S k G) (M : S k L) :
    Function.Bijective (transpose D hG hL (N := N) (M := M)) := by
  constructor
  · intro a a' h
    apply hom_ext
    intro y
    obtain ⟨x, rfl⟩ := project_surjective D hG N y
    rw [← transpose_one D hG hL, ← transpose_one D hG hL, h]
  · intro b
    obtain ⟨c,hc⟩ := lift_map hG (onto (standard D hG) M) (onto_surjective (standard D hG) M) b
    refine ⟨SmoothRep.imageι (op D hG N) ≫ (pull ι D.cont).map c ≫ atOne ι D.cont M, ?_⟩
    apply hom_ext
    intro x
    apply Subtype.ext
    apply ev_ext
    intro g
    rw [transpose_apply]
    exact (standard_natural D hG c x g).symm.trans
      (congrArg (fun z : (ind D hG).obj M => ev ι M g z.val) (hc x))

/-- The canonical hom-set equivalence for parahoric restriction on the left. -/
def rightHom (N : S k G) (M : S k L) : ((res D hG).obj N ⟶ M) ≃ (N ⟶ (ind D hG).obj M) :=
  Equiv.ofBijective _ (transpose_bijective D hG hL N M)

/-- Restriction is left adjoint to induction on the full smooth categories. -/
def rightAdj : (res D hG) ⊣ (ind D hG) := Adjunction.mkOfHomEquiv
  { homEquiv := rightHom D hG hL
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply (rightHom D hG hL X' Y).injective
      rw [Equiv.apply_symm_apply]
      obtain ⟨a, rfl⟩ := (rightHom D hG hL X Y).surjective g
      rw [Equiv.symm_apply_apply]
      apply hom_ext
      intro x
      apply Subtype.ext
      apply ev_ext
      intro t
      change ev ι Y t (hom (transpose D hG hL a) (hom f x)).val =
        ev ι Y t (hom (transpose D hG hL ((res D hG).map f ≫ a)) x).val
      rw [transpose_apply, transpose_apply, ← (hom f).isIntertwining, project_natural]
      rfl
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply hom_ext
      intro x
      apply Subtype.ext
      apply ev_ext
      intro t
      change ev ι Y' t (hom (transpose D hG hL (f ≫ g)) x).val =
        hom g (ev ι Y t (hom (transpose D hG hL f) x).val)
      rw [transpose_apply, transpose_apply]
      rfl }

theorem rightAdj_apply (a : (res D hG).obj N ⟶ M) (x : N) (g : G) :
    ev ι M g (hom ((rightAdj D hG hL).homEquiv N M a) x).val =
      hom a (hom (project D hG N) (N.representation g x)) := by
  rw [rightAdj, Adjunction.mkOfHomEquiv_homEquiv]
  exact transpose_apply D hG hL a x g

theorem rightCounit_apply (M : S k L) (x : (ind D hG).obj M) :
    hom ((rightAdj D hG hL).counit.app M) (hom (project D hG ((ind D hG).obj M)) x) = ev ι M 1 x.val := by
  have h := rightAdj_apply D hG hL (N := (ind D hG).obj M) (((rightAdj D hG hL).homEquiv _ M).symm (𝟙 _)) x 1
  rw [map_one, Module.End.one_apply, Equiv.apply_symm_apply,
    Adjunction.homEquiv_counit, (res D hG).map_id, Category.id_comp] at h
  exact h.symm

end Langlands.Parahoric.Coefficients
