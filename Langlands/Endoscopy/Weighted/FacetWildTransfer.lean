import Langlands.Endoscopy.Weighted.FacetWildFixers

/-! # Transfer from the nearby position on all leading terms -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Wild

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {v w : ToralPoint D ℚ} {t : Transport R k} {d s : ℚ} {e : ℕ}

private theorem project_eq (hv : t.Position v) (hw : t.Position w) (Z Y : t.grade v d) :
    t.project w s v d hw hv Z = t.project w s v d hw hv Y ↔
      ∀ a : Option R, changeAt v w a = s - d → EqualAt Z.val Y.val a := by
  rw [t.project_eq_iff]
  simp_rw [change_eq_iff]
  constructor
  · rintro ⟨ht, hr⟩ (_ | a)
    · exact ht
    · exact hr a
  · exact fun h => ⟨h none, fun a => h (some a)⟩

private theorem back_project (hv : t.Position v) (hw : t.Position w) (Z : t.grade v d) :
    let Y := t.project v d w s hv hw (t.project w s v d hw hv Z)
    Y ∈ t.allowed w s v d ∧ t.project w s v d hw hv Y = t.project w s v d hw hv Z := by
  dsimp only
  constructor
  · refine ⟨fun h => ?_, fun a h => ?_⟩
    · simp [Transport.project, h.ne, h.ne']
    · simp [Transport.project, h.ne']
  · rw [t.project_eq_iff]
    refine ⟨fun h => ?_, fun a h => ?_⟩
    · simp [Transport.project, h]
    · simp [Transport.project, h]

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {f : C.Coordinates} {g : rationalPoints C.G}

private theorem Preserves.project (h : Preserves f v w g) (hv : t.Position v) (hw : t.Position w)
    (hd : (f.leading v d).range ≤ t.grade v d) {X X' Y Y' : f.lattice v d}
    (hx : X'.val = g • X.val) (hy : Y'.val = g • Y.val)
    (he : t.project w s v d hw hv (f.reduce v d t hd X) =
      t.project w s v d hw hv (f.reduce v d t hd Y)) :
    t.project w s v d hw hv (f.reduce v d t hd X') =
      t.project w s v d hw hv (f.reduce v d t hd Y') := by
  rw [project_eq] at he ⊢
  exact fun a ha => h.congr hx hy a fun c hc => he c (hc.trans ha)

/-- At an aligned depth, lift the selected coordinates back to the old grade.
This produces a pair at the new position realizing exactly the projected input
and output of the original pair. -/
theorem Preserves.lift (h : Preserves f v w g) (hc : C.Realizes t)
    (hv : t.Position v) (hw : t.Position w) (hf : f.Gridded e)
    (hcl : CellClosure (cuts R) e (w, s) (v, d)) (hg : g ∈ C.fixer v) (hg' : g ∈ C.fixer w)
    {X X' : f.lattice v d} (hx : X'.val = g • X.val) :
    ∃ U U' : f.lattice w s, U'.val = g • U.val ∧
      f.leading w s U = (t.project w s v d hw hv
        (f.reduce v d t (hc.leading_range d hv f).le X)).val ∧
      f.leading w s U' = (t.project w s v d hw hv
        (f.reduce v d t (hc.leading_range d hv f).le X')).val := by
  let hd := (hc.leading_range d hv f).le
  let hs := (hc.leading_range s hw f).le
  obtain ⟨hle, hdet, hproj⟩ := hf.closureAt hw hv hs hd hcl
  let Z := f.reduce v d t hd X
  obtain ⟨Y, hY⟩ := f.reduce_surjective v d t (hc.leading_range d hv f)
    (t.project v d w s hv hw (t.project w s v d hw hv Z))
  have hpart : f.reduce v d t hd Y ∈ t.allowed w s v d ∧
      t.project w s v d hw hv (f.reduce v d t hd Y) = t.project w s v d hw hv Z := by
    rw [hY]
    exact back_project hv hw Z
  let Y' : f.lattice v d := ⟨g • Y.val, f.smul_mem_lattice hg Y.property⟩
  have hp' := h.project hv hw hd (X := Y) (X' := Y') (Y := X) (Y' := X') rfl hx hpart.2
  let U : f.lattice w s := ⟨Y.val, (hdet Y).mp hpart.1⟩
  let U' : f.lattice w s := ⟨g • Y.val, f.smul_mem_lattice hg' U.property⟩
  exact ⟨U, U', rfl, congrArg Subtype.val ((hproj U).symm.trans hpart.2),
    congrArg Subtype.val ((hproj U').symm.trans hp')⟩

private theorem zero_off_grid (hf : f.Gridded e) (X : f.lattice v d) {a : Option R}
    (ha : ¬ OnGrid e (cuts R a (v, d))) : EqualAt (f.leading v d X) 0 a := by
  cases a with
  | none =>
    change (f.leading v d X).1 = 0
    apply LinearMap.ext
    intro χ
    exact (P.graded.ker_reduce d (f.toralPiece v d X χ)).mpr
      ((((f.mem_lattice v d _).mp X.property).1 χ).lt_of_ne
        fun he => ha (hf.1 X.val χ d he.symm))
  | some a =>
    exact (P.graded.ker_reduce (rootDepth v d a)
      ⟨(f.coords X.val).2 a, X.property.2 a⟩).mpr
      ((((f.mem_lattice v d _).mp X.property).2 a).lt_of_ne
        fun he => ha (hf.2 X.val a _ he.symm))

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q} {b : E.Coordinates} {g' : rationalPoints E.G}

/-- A single matching pair at the perturbed position matches at the original
position in every depth, provided both actions respect the displacement there. -/
theorem transfer (hc : C.Realizes t) (hc' : E.Realizes t) (hv : t.Position v) (hw : t.Position w)
    (hn : Near R e v w) (hf : f.Gridded e) (hb : b.Gridded e)
    (hg : g ∈ C.fixer v) (hg' : g ∈ C.fixer w) (hh : g' ∈ E.fixer v) (hh' : g' ∈ E.fixer w)
    (h : Preserves f v w g) (h' : Preserves b v w g') (hm : f.Matches b w g g') :
    f.Matches b v g g' := by
  intro d X X' Y Y' hx hy he
  have hd := (hc.leading_range d hv f).le
  have hd' := (hc'.leading_range d hv b).le
  have hxy : f.reduce v d t hd X = b.reduce v d t hd' Y := Subtype.ext he
  apply equal_of_forall
  intro a
  by_cases ha : OnGrid e (cuts R a (v, d))
  · let s := d + changeAt v w a
    have hcl : CellClosure (cuts R) e (w, s) (v, d) := hn.closure ha
    obtain ⟨U, U', hu, hu₁, hu₂⟩ := h.lift hc hv hw hf hcl hg hg' hx
    obtain ⟨V, V', hv', hv₁, hv₂⟩ := h'.lift hc' hv hw hb hcl hh hh' hy
    have hUV : f.leading w s U = b.leading w s V := by rw [hu₁, hv₁, hxy]
    have hout := hm s U U' V V' hu hv' hUV
    have heq : t.project w s v d hw hv (f.reduce v d t hd X') =
        t.project w s v d hw hv (b.reduce v d t hd' Y') :=
      Subtype.ext (hu₂.symm.trans (hout.trans hv₂))
    exact (project_eq hv hw _ _).mp heq a (by unfold s; ring)
  · have h₁ := zero_off_grid hf X' ha
    have h₂ := zero_off_grid hb Y' ha
    cases a <;> simp only [EqualAt] at h₁ h₂ ⊢ <;> exact h₁.trans h₂.symm

end Langlands.Endoscopy.Weighted.Facet.Wild
