import Langlands.Cohomology.ArtinComparison.AnalyticFrameCoordinates
import Langlands.Cohomology.ArtinComparison.ProperGAGAFrames
import Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeKernels
import Langlands.AlgebraicGeometry.Picard.CocycleLineBundleProof
import Langlands.AlgebraicGeometry.Modules.AffineBasisFrames

/-! # Finite locally free modules glued from matrix cocycles -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Matrix
open Langlands.AlgebraicGeometry.Picard.CocycleGluing

namespace Langlands.Cohomology.ArtinComparison.MatrixCocycle

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}}

/-- Restriction of regular functions, as a ring homomorphism. -/
abbrev res {V W : X.Opens} (h : W ≤ V) : Γ(X, V) →+* Γ(X, W) :=
  (X.presheaf.map (homOfLE h).op).hom

theorem res_res' {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (a : Γ(X, U)) :
    res h' (res h a) = res (h'.trans h) a :=
  res_res h h' a

theorem res_self' {U : X.Opens} (h : U ≤ U) (a : Γ(X, U)) : res h a = a :=
  res_self h a

@[simp]
theorem res_comp_res {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) :
    ⇑(res h') ∘ ⇑(res h) = ⇑(res (h'.trans h)) :=
  funext fun a ↦ res_res' h h' a

theorem res_mulVec {V W : X.Opens} (h : W ≤ V) {m n : Type} [Fintype n]
    (M : Matrix m n Γ(X, V)) (v : n → Γ(X, V)) (i : m) :
    res h ((M *ᵥ v) i) = (M.map (res h) *ᵥ fun j ↦ res h (v j)) i :=
  RingHom.map_mulVec (res h) M v i

theorem regularMatrixRestrict_eq {U V : X.Opens} (h : V ≤ U) {m n : Type}
    (M : Matrix m n Γ(X, U)) : regularMatrixRestrict h M = M.map (res h) :=
  rfl

variable {ι : Type} (U : ι → X.Opens) (κ : ι → Type)

/-- The chart of a coordinate index. -/
abbrev chart : (Σ a, κ a) → X.Opens := fun p ↦ U p.1

variable {U κ} [∀ a, Fintype (κ a)]
  (g : ∀ a b, Matrix (κ a) (κ b) Γ(X, U a ⊓ U b))

/-- The cocycle identity on any open inside a triple overlap. -/
theorem cocycle_res [∀ a, DecidableEq (κ a)] (hg : IsRegularMatrixCocycle U g) (a b c : ι) {W : X.Opens}
    (hab : W ≤ U a ⊓ U b) (hbc : W ≤ U b ⊓ U c) (hac : W ≤ U a ⊓ U c) :
    (g a b).map (res hab) * (g b c).map (res hbc) = (g a c).map (res hac) := by
  have hW : W ≤ U a ⊓ U b ⊓ U c := le_inf hab (hbc.trans inf_le_right)
  have h := congrArg (fun M ↦ M.map (res hW)) (hg.2 a b c)
  simp only [regularMatrixRestrict_eq, Matrix.map_mul, Matrix.map_map, res_comp_res] at h
  exact h

/-- Families `s` of coordinate vectors on the pieces `V ⊓ U a` of `V` satisfying
`s a = g a b * s b` on every open inside `V ⊓ U a ⊓ U b`. -/
def Compat {V : X.Opens} (s : Fam (chart U κ) V) : Prop :=
  ∀ (a b : ι) (W : X.Opens) (ha : W ≤ V ⊓ U a) (hb : W ≤ V ⊓ U b),
    (fun k ↦ res ha (s ⟨a, k⟩)) =
      (g a b).map (res (le_inf (ha.trans inf_le_right) (hb.trans inf_le_right))) *ᵥ
        fun k ↦ res hb (s ⟨b, k⟩)

theorem compat_zero {V : X.Opens} : Compat g (0 : Fam (chart U κ) V) := by
  intro a b W ha hb
  have e : ∀ (c : ι) (hc : W ≤ V ⊓ U c),
      (fun k ↦ res hc ((0 : Fam (chart U κ) V) ⟨c, k⟩)) = 0 :=
    fun c hc ↦ funext fun k ↦ map_zero (res hc)
  rw [e a ha, e b hb, Matrix.mulVec_zero]

theorem compat_add {V : X.Opens} {s t : Fam (chart U κ) V} (hs : Compat g s)
    (ht : Compat g t) : Compat g (s + t) := by
  intro a b W ha hb
  have e : ∀ (c : ι) (hc : W ≤ V ⊓ U c),
      (fun k ↦ res hc ((s + t) ⟨c, k⟩)) =
        (fun k ↦ res hc (s ⟨c, k⟩)) + fun k ↦ res hc (t ⟨c, k⟩) :=
    fun c hc ↦ funext fun k ↦ map_add (res hc) _ _
  rw [e a ha, e b hb, hs a b W ha hb, ht a b W ha hb, Matrix.mulVec_add]

theorem compat_smul {V : X.Opens} (r : Γ(X, V)) {s : Fam (chart U κ) V}
    (hs : Compat g s) : Compat g (r • s) := by
  intro a b W ha hb
  have e : ∀ (c : ι) (hc : W ≤ V ⊓ U c),
      (fun k ↦ res hc ((r • s) ⟨c, k⟩)) =
        res (hc.trans inf_le_left) r • fun k ↦ res hc (s ⟨c, k⟩) := by
    intro c hc
    funext k
    change res hc (res (inf_le_left : V ⊓ U c ≤ V) r * s ⟨c, k⟩) =
      res (hc.trans inf_le_left) r * res hc (s ⟨c, k⟩)
    rw [map_mul, res_res']
  rw [e a ha, e b hb, hs a b W ha hb, Matrix.mulVec_smul]

omit [∀ a, Fintype (κ a)] in
theorem famRes_chart {V V' : X.Opens} (h : V' ≤ V) (s : Fam (chart U κ) V) (a : ι) (k : κ a) :
    famRes (chart U κ) h s ⟨a, k⟩ = res (inf_le_inf_right (U a) h) (s ⟨a, k⟩) :=
  rfl

theorem compat_res {V V' : X.Opens} (h : V' ≤ V) {s : Fam (chart U κ) V}
    (hs : Compat g s) : Compat g (famRes (chart U κ) h s) := by
  intro a b W ha hb
  have e : ∀ (c : ι) (hc : W ≤ V' ⊓ U c),
      (fun k ↦ res hc (famRes (chart U κ) h s ⟨c, k⟩)) =
        fun k ↦ res (hc.trans (inf_le_inf_right (U c) h)) (s ⟨c, k⟩) := by
    intro c hc
    funext k
    rw [famRes_chart, res_res']
  rw [e a ha, e b hb]
  exact hs a b W _ _

/-- The sheaf submodule of compatible families. -/
def submodule : SheafOfModules.Submodule (famSheaf (chart U κ)) where
  obj V :=
    { carrier := {s | Compat g (s : Fam (chart U κ) V.unop)}
      add_mem' := fun hs ht ↦ compat_add g hs ht
      zero_mem' := compat_zero g
      smul_mem' := fun r _ hs ↦ compat_smul g r hs }
  map f _ hs := compat_res g (leOfHom f.unop) hs
  isSheaf V s hs := by
    intro a b W ha hb
    funext k
    apply eq_of_local
    intro x hxW
    obtain ⟨W', f, hf, hxW'⟩ := hs x (ha hxW).1
    have hW'V : W' ≤ V.unop := leOfHom f
    have hf' : Compat g (famRes (chart U κ) hW'V (s : Fam (chart U κ) V.unop)) := hf
    refine ⟨W ⊓ W', inf_le_left, ⟨hxW, hxW'⟩, ?_⟩
    have key := congrFun (hf' a b (W ⊓ W')
      (le_inf inf_le_right ((inf_le_left.trans ha).trans inf_le_right))
      (le_inf inf_le_right ((inf_le_left.trans hb).trans inf_le_right))) k
    simp only [famRes_chart, res_res'] at key
    change res (inf_le_left : W ⊓ W' ≤ W) (res ha (s ⟨a, k⟩)) =
      res (inf_le_left : W ⊓ W' ≤ W) (((g a b).map _ *ᵥ fun k ↦ res hb (s ⟨b, k⟩)) k)
    rw [res_res', key, res_mulVec, Matrix.map_map, res_comp_res]
    simp only [res_res']

/-- The sheaf of modules glued from the matrix cocycle `g`. -/
def sheaf : X.Modules := (submodule g).toSheafOfModules

/-- A section of the glued sheaf from a compatible family. -/
def mk {V : X.Opens} (s : Fam (chart U κ) V) (hs : Compat g s) : Γ(sheaf g, V) := ⟨s, hs⟩

/-- The family underlying a section of the glued sheaf. -/
def coord {V : X.Opens} (m : Γ(sheaf g, V)) : Fam (chart U κ) V := m.1

theorem coord_mk {V : X.Opens} (s : Fam (chart U κ) V) (hs : Compat g s) :
    coord g (mk g s hs) = s :=
  rfl

theorem compat_coord {V : X.Opens} (m : Γ(sheaf g, V)) : Compat g (coord g m) := m.2

theorem ext_coord {V : X.Opens} {m m' : Γ(sheaf g, V)} (h : coord g m = coord g m') :
    m = m' :=
  Subtype.ext h

theorem coord_add {V : X.Opens} (m m' : Γ(sheaf g, V)) :
    coord g (m + m') = coord g m + coord g m' :=
  rfl

theorem coord_smul {V : X.Opens} (r : Γ(X, V)) (m : Γ(sheaf g, V)) :
    coord g (r • m) = r • coord g m :=
  rfl

theorem coord_restrict {V W : X.Opens} (h : W ≤ V) (m : Γ(sheaf g, V)) :
    coord g ((sheaf g).presheaf.map (homOfLE h).op m) = famRes (chart U κ) h (coord g m) :=
  rfl

/-- The coordinates of a section, as a linear map. -/
def coordₗ (V : X.Opens) : Γ(sheaf g, V) →ₗ[Γ(X, V)] Fam (chart U κ) V where
  toFun := coord g
  map_add' := coord_add g
  map_smul' := coord_smul g

/-- Evaluation of families at a coordinate index, as an additive map. -/
def evalₗ {V : X.Opens} (p : Σ a, κ a) : Fam (chart U κ) V →+ Γ(X, V ⊓ U p.1) where
  toFun s := s p
  map_zero' := rfl
  map_add' _ _ := rfl

section Generators

variable [∀ a, DecidableEq (κ a)]

/-- The `k`-th local generator over an open `V ≤ U c`: its coordinates on the chart `U a`
form the `k`-th column of `g a c`. -/
def gen (c : ι) {V : X.Opens} (hV : V ≤ U c) (k : κ c) : Fam (chart U κ) V :=
  fun p ↦ res (le_inf inf_le_right (inf_le_left.trans hV) : V ⊓ U p.1 ≤ U p.1 ⊓ U c)
    (g p.1 c p.2 k)

theorem gen_compat (hg : IsRegularMatrixCocycle U g) (c : ι) {V : X.Opens} (hV : V ≤ U c)
    (k : κ c) : Compat g (gen g c hV k) := by
  intro a b W ha hb
  funext j
  have h := congrFun (congrFun (cocycle_res g hg a b c
    (le_inf (ha.trans inf_le_right) (hb.trans inf_le_right))
    (le_inf (hb.trans inf_le_right) ((hb.trans inf_le_left).trans hV))
    (le_inf (ha.trans inf_le_right) ((ha.trans inf_le_left).trans hV))) j) k
  simp only [Matrix.mul_apply, Matrix.map_apply] at h
  simp only [gen, res_res', Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact h.symm

/-- The local generators as sections of the glued sheaf. -/
def genSec (hg : IsRegularMatrixCocycle U g) (c : ι) {V : X.Opens} (hV : V ≤ U c)
    (k : κ c) : Γ(sheaf g, V) :=
  mk g (gen g c hV k) (gen_compat g hg c hV k)

theorem map_genSec (hg : IsRegularMatrixCocycle U g) (c : ι) {V W : X.Opens} (h : W ≤ V)
    (hV : V ≤ U c) (k : κ c) :
    (sheaf g).val.map (homOfLE h).op (genSec g hg c hV k) = genSec g hg c (h.trans hV) k := by
  apply ext_coord
  funext p
  change res _ (res _ (g p.1 c p.2 k)) = res _ (g p.1 c p.2 k)
  rw [res_res']

/-- The coordinates of the section with coordinate vector `x` in the chart `c`. -/
def lift (c : ι) {V : X.Opens} (hV : V ≤ U c) (x : κ c → Γ(X, V)) : Fam (chart U κ) V :=
  fun p ↦ ((g p.1 c).map (res (le_inf inf_le_right (inf_le_left.trans hV) :
      V ⊓ U p.1 ≤ U p.1 ⊓ U c)) *ᵥ fun k ↦ res (inf_le_left : V ⊓ U p.1 ≤ V) (x k)) p.2

theorem coord_sum_genSec (hg : IsRegularMatrixCocycle U g) (c : ι) {V : X.Opens}
    (hV : V ≤ U c) (x : κ c → Γ(X, V)) :
    coord g (∑ k, x k • genSec g hg c hV k) = lift g c hV x := by
  funext p
  change evalₗ p (coordₗ g V (∑ k, x k • genSec g hg c hV k)) = _
  rw [map_sum, map_sum]
  simp only [map_smul]
  change ∑ k, res (inf_le_left : V ⊓ U p.1 ≤ V) (x k) * gen g c hV k p = _
  simp only [lift, gen, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Over an open inside the chart `U c`, the local generators form a basis of the sections
of the glued sheaf. -/
theorem sum_genSec_bijective (hg : IsRegularMatrixCocycle U g) (c : ι) {V : X.Opens}
    (hV : V ≤ U c) :
    Function.Bijective fun x : κ c → Γ(X, V) ↦ ∑ k, x k • genSec g hg c hV k := by
  have hVc : V ≤ V ⊓ U c := le_inf le_rfl hV
  have e : ∀ z : Γ(X, V), res hVc (res (inf_le_left : V ⊓ U c ≤ V) z) = z := fun z ↦ by
    rw [res_res', res_self']
  have hdiag : ∀ x : κ c → Γ(X, V), (fun k ↦ lift g c hV x ⟨c, k⟩) =
      fun k ↦ res (inf_le_left : V ⊓ U c ≤ V) (x k) := by
    intro x
    funext k
    have h1 : (g c c).map (res (le_inf inf_le_right (inf_le_left.trans hV) :
        V ⊓ U c ≤ U c ⊓ U c)) = 1 := by
      rw [hg.1 c]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    simp only [lift]
    rw [h1, Matrix.one_mulVec]
  constructor
  · intro x y hxy
    have h := congrArg (fun m ↦ fun k ↦ coord g m ⟨c, k⟩) hxy
    simp only [coord_sum_genSec] at h
    rw [hdiag, hdiag] at h
    funext k
    rw [← e (x k), ← e (y k)]
    exact congrArg (res hVc) (congrFun h k)
  · intro m
    refine ⟨fun k ↦ res hVc (coord g m ⟨c, k⟩), ext_coord g ?_⟩
    rw [coord_sum_genSec]
    funext p
    have h := congrFun (compat_coord g m p.1 c (V ⊓ U p.1) (le_rfl)
      (le_inf inf_le_left (inf_le_left.trans hV))) p.2
    simp only [res_self'] at h
    rw [h]
    simp only [lift, res_res']

/-- The trivialization of the glued sheaf on the chart `U c` by the local generators. -/
def frame (hg : IsRegularMatrixCocycle U g) (c : ι) :
    SheafOfModules.free (κ c) ≅ (sheaf g).over (U c) :=
  LocalFrame.ofSections (genSec g hg c le_rfl) fun W hW ↦ by
    simp only [map_genSec]
    exact sum_genSec_bijective g hg c (hW.trans le_rfl)

theorem frameBasis_frame (hg : IsRegularMatrixCocycle U g) (c : ι) {V : X.Opens}
    (hV : V ≤ U c) (k : κ c) :
    LocalFrame.frameBasis (frame g hg c) hV k = genSec g hg c hV k := by
  rw [frame, LocalFrame.frameBasis_ofSections, map_genSec]

/-- Over an open inside two charts, each local generator of one chart is the combination of
the local generators of the other chart with coefficients given by `g`. -/
theorem genSec_eq_sum (hg : IsRegularMatrixCocycle U g) {a b : ι} {V : X.Opens} (ha : V ≤ U a)
    (hb : V ≤ U b) (k : κ a) :
    genSec g hg a ha k = ∑ j, res (le_inf hb ha) (g b a j k) • genSec g hg b hb j := by
  apply ext_coord
  rw [coord_sum_genSec]
  funext p
  have h := congrFun (congrFun (cocycle_res g hg p.1 b a (W := V ⊓ U p.1)
    (le_inf inf_le_right (inf_le_left.trans hb)) (le_inf (inf_le_left.trans hb) (inf_le_left.trans ha))
    (le_inf inf_le_right (inf_le_left.trans ha))) p.2) k
  simp only [Matrix.mul_apply, Matrix.map_apply] at h
  change res _ (g p.1 a p.2 k) = _
  simp only [lift, Matrix.mulVec, dotProduct, Matrix.map_apply, res_res']
  exact h.symm

/-- In the local frames of the glued sheaf, the frame changes are the matrices `g`. -/
theorem frameChange_frame (hg : IsRegularMatrixCocycle U g) {a b : ι} {V : X.Opens}
    (hb : V ≤ U b) (ha : V ≤ U a) :
    LocalFrame.frameChange (S := X.sheaf) (frame g hg b) (frame g hg a) hb ha =
      (g b a).map (res (le_inf hb ha)) := by
  apply Matrix.ext
  intro i k
  change (LocalFrame.frameBasis (frame g hg b) hb).repr
    (LocalFrame.frameBasis (frame g hg a) ha k) i = _
  rw [frameBasis_frame, genSec_eq_sum g hg ha hb]
  simp_rw [← frameBasis_frame g hg b hb]
  rw [Module.Basis.repr_sum_self]
  rfl

/-- The glued sheaf is finite locally free when the charts cover `X`. -/
theorem isFiniteLocallyFreeModule_sheaf (hU : ⨆ a, U a = ⊤) (hg : IsRegularMatrixCocycle U g) :
    IsFiniteLocallyFreeModule (sheaf g) := by
  intro x
  have hx : x ∈ ⨆ a, U a := by
    rw [hU]
    trivial
  obtain ⟨c, hc⟩ := Opens.mem_iSup.mp hx
  exact ⟨U c, hc, Fintype.card (κ c),
    ⟨SheafOfModules.freeFunctor.mapIso (Fintype.equivFin (κ c)).symm.toIso ≪≫ frame g hg c⟩⟩

end Generators

end Langlands.Cohomology.ArtinComparison.MatrixCocycle
