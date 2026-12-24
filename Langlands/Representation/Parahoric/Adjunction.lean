import Langlands.Representation.Parahoric.Functors
import Mathlib.CategoryTheory.Adjunction.Basic

/-! # Parahoric induction as a right adjoint -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Parahoric

open CategoryTheory SmoothRep
universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

open _root_.Representation.IntertwiningMap in
theorem extend_map {X Y Z : S G} (i : X ⟶ Y) (hi : Function.Injective (hom i)) (a : X ⟶ Z) :
    ∃ b : Y ⟶ Z, ∀ x, hom b (hom i x) = hom a x := by
  let : IsSemisimpleModule (MonoidAlgebra ℂ G) Y.representation.asModule :=
    (Renard.CompactRepresentation.compactGroupSmoothRepresentation G Y).2.2.1
  obtain ⟨b,hb⟩ := IsSemisimpleModule.extension_property (equivLinearMapAsModule _ _ (hom i))
    hi (equivLinearMapAsModule _ _ (hom a))
  exact ⟨ofHom ((equivLinearMapAsModule _ _).symm b), fun x => LinearMap.congr_fun hb x⟩

open _root_.Representation.IntertwiningMap in
theorem lift_map {X Y Z : S G} (p : Y ⟶ Z) (hp : Function.Surjective (hom p)) (a : X ⟶ Z) :
    ∃ b : X ⟶ Y, ∀ x, hom p (hom b x) = hom a x := by
  let : IsSemisimpleModule (MonoidAlgebra ℂ G) Y.representation.asModule :=
    (Renard.CompactRepresentation.compactGroupSmoothRepresentation G Y).2.2.1
  obtain ⟨b,hb⟩ := IsSemisimpleModule.lifting_property (equivLinearMapAsModule _ _ (hom p))
    hp (equivLinearMapAsModule _ _ (hom a))
  exact ⟨ofHom ((equivLinearMapAsModule _ _).symm b), fun x => LinearMap.congr_fun hb x⟩

namespace Pair

variable {L : Type u} [Group L] [TopologicalSpace L] {ι : L →* G} (D : Pair ι)
  {N N' : S G} {M M' : S L}

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem project_natural (f : N ⟶ N') (x : N) :
    hom (D.project N') (hom f x) = hom (D.res.map f) (hom (D.project N) x) := by
  apply Subtype.ext
  change avg N' D.U (avg N' D.V (hom f x)) = hom f (avg N D.U (avg N D.V x))
  rw [avg_natural D.U (hom f), avg_natural D.V (hom f)]

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem standard_natural (b : N ⟶ (functions ι).obj M) (x : N) (g : G) :
    ev ι M g (hom (D.standard.app M) (hom b x)) =
      ev ι M 1 (hom b (hom (D.project N) (N.representation g x)).val) := by
  rw [D.standard_apply, ← (hom b).isIntertwining, ← avg_natural D.V (hom b),
    ← avg_natural D.U (hom b), project_val]

variable [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]

omit [T2Space G] [TotallyDisconnectedSpace G] in
private theorem exists_transpose (a : D.res.obj N ⟶ M) :
    ∃ b : N ⟶ D.ind.obj M, ∀ x g, ev ι M g (hom b x).val =
      hom a (hom (D.project N) (N.representation g x)) := by
  obtain ⟨c,hc⟩ := extend_map (SmoothRep.imageι (D.op N)) (Submodule.injective_subtype _) a
  refine ⟨coeff c ≫ onto D.standard M, fun x g => ?_⟩
  change ev ι M g (hom (D.standard.app M) (hom (coeff c) x)) = _
  rw [D.standard_natural]
  let z := hom (D.project N) (N.representation g x)
  change hom c (N.representation 1 z.val) = hom a z
  rw [map_one, Module.End.one_apply]
  exact hc z

/-- Frobenius map after projection to the ordered image. -/
def transpose (a : D.res.obj N ⟶ M) : N ⟶ D.ind.obj M := (D.exists_transpose a).choose

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem transpose_apply (a : D.res.obj N ⟶ M) (x : N) (g : G) :
    ev ι M g (hom (D.transpose a) x).val = hom a (hom (D.project N) (N.representation g x)) :=
  (D.exists_transpose a).choose_spec x g

omit [T2Space G] [TotallyDisconnectedSpace G] in
theorem transpose_one (a : D.res.obj N ⟶ M) (x : N) :
    ev ι M 1 (hom (D.transpose a) x).val = hom a (hom (D.project N) x) := by
  rw [transpose_apply, map_one, Module.End.one_apply]

theorem transpose_bijective (N : S G) (M : S L) :
    Function.Bijective (D.transpose (N := N) (M := M)) := by
  constructor
  · intro a a' h
    apply hom_ext
    intro y
    obtain ⟨x, rfl⟩ := D.project_surjective N y
    rw [← D.transpose_one, ← D.transpose_one, h]
  · intro b
    obtain ⟨c,hc⟩ := lift_map (onto D.standard M) (onto_surjective D.standard M) b
    refine ⟨SmoothRep.imageι (D.op N) ≫ (pull ι D.cont).map c ≫ atOne ι D.cont M, ?_⟩
    apply hom_ext
    intro x
    apply Subtype.ext
    apply ev_ext
    intro g
    rw [transpose_apply]
    exact (D.standard_natural c x g).symm.trans
      (congrArg (fun z : D.ind.obj M => ev ι M g z.val) (hc x))

/-- The canonical hom-set equivalence for parahoric restriction on the left. -/
def rightHom (N : S G) (M : S L) : (D.res.obj N ⟶ M) ≃ (N ⟶ D.ind.obj M) :=
  Equiv.ofBijective _ (D.transpose_bijective N M)

/-- Restriction is left adjoint to induction on the full smooth categories. -/
def rightAdj : D.res ⊣ D.ind := Adjunction.mkOfHomEquiv
  { homEquiv := D.rightHom
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply (D.rightHom X' Y).injective
      rw [Equiv.apply_symm_apply]
      obtain ⟨a, rfl⟩ := (D.rightHom X Y).surjective g
      rw [Equiv.symm_apply_apply]
      apply hom_ext
      intro x
      apply Subtype.ext
      apply ev_ext
      intro t
      change ev ι Y t (hom (D.transpose a) (hom f x)).val =
        ev ι Y t (hom (D.transpose (D.res.map f ≫ a)) x).val
      rw [transpose_apply, transpose_apply, ← (hom f).isIntertwining, project_natural]
      rfl
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply hom_ext
      intro x
      apply Subtype.ext
      apply ev_ext
      intro t
      change ev ι Y' t (hom (D.transpose (f ≫ g)) x).val =
        hom g (ev ι Y t (hom (D.transpose f) x).val)
      rw [transpose_apply, transpose_apply]
      rfl }

theorem rightAdj_apply (a : D.res.obj N ⟶ M) (x : N) (g : G) :
    ev ι M g (hom (D.rightAdj.homEquiv N M a) x).val =
      hom a (hom (D.project N) (N.representation g x)) := by
  rw [rightAdj, Adjunction.mkOfHomEquiv_homEquiv]
  exact D.transpose_apply a x g

theorem rightCounit_apply (M : S L) (x : D.ind.obj M) :
    hom (D.rightAdj.counit.app M) (hom (D.project (D.ind.obj M)) x) = ev ι M 1 x.val := by
  have h := D.rightAdj_apply (N := D.ind.obj M) ((D.rightAdj.homEquiv _ M).symm (𝟙 _)) x 1
  rw [map_one, Module.End.one_apply, Equiv.apply_symm_apply,
    Adjunction.homEquiv_counit, D.res.map_id, Category.id_comp] at h
  exact h.symm

end Pair
end Langlands.Parahoric
