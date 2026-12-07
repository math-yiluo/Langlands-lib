import Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraization
import Langlands.Cohomology.ArtinComparison.ProperGAGAFrameCoordinates
import Langlands.AlgebraicGeometry.Modules.BasisHomGluing
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Vec

/-! # Algebraization of vector bundle morphisms from comparison of global sections -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace SheafOfModules Matrix
open scoped Kronecker

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Frames

variable {X : TopCat.{0}} {S : X.Sheaf RingCat.{0}} {M : SheafOfModules.{0} S}
  {U V W : Opens X} {ι : Type} [Fintype ι]

private def frameBasis (b : free ι ≅ M.over U) (hV : V ≤ U) :
    Module.Basis ι (S.obj.obj (op V)) (M.val.obj (op V)) :=
  freeSectionsBasis b (op (Over.mk (homOfLE hV)))

private theorem frameBasis_restrict (b : free ι ≅ M.over U) (hV : V ≤ U) (hW : W ≤ V)
    (j : ι) : M.val.map (homOfLE hW).op (frameBasis b hV j) = frameBasis b (hW.trans hV) j := by
  let i : Over.mk (homOfLE (hW.trans hV)) ⟶ Over.mk (homOfLE hV) := Over.homMk (homOfLE hW)
  have h := PresheafOfModules.naturality_apply (ιFree j ≫ b.hom).val i.op
    (1 : S.obj.obj (op V))
  have hone : (unit (S.over U)).val.map i.op (1 : S.obj.obj (op V)) =
      (1 : S.obj.obj (op W)) :=
    PresheafOfModules.unit_map_one (S.over U).obj i.op
  rw [hone] at h
  unfold frameBasis
  erw [freeSectionsBasis_apply b (op (Over.mk (homOfLE hV))) j,
    freeSectionsBasis_apply b (op (Over.mk (homOfLE (hW.trans hV)))) j]
  exact h.symm

end Frames

private theorem basis_repr_semilinear {A B M N ι : Type} [Semiring A] [Semiring B]
    [AddCommMonoid M] [AddCommMonoid N] [Module A M] [Module B N] [Fintype ι]
    {f : A →+* B} (b : Module.Basis ι A M) (c : Module.Basis ι B N) (l : M →ₛₗ[f] N)
    (hl : ∀ j, l (b j) = c j) (x : M) (j : ι) : c.repr (l x) j = f (b.repr x j) := by
  classical
  calc
    c.repr (l x) j = c.repr (l (∑ k, b.repr x k • b k)) j := by rw [b.sum_repr]
    _ = f (b.repr x j) := by
      simp only [map_sum, map_smulₛₗ, hl, Module.Basis.repr_self, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        RingHom.id_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · simp

private theorem frameBasis_repr_restrict {X : TopCat.{0}} {S : X.Sheaf RingCat.{0}}
    {M : SheafOfModules.{0} S}
    {U V W : Opens X} {ι : Type} [Fintype ι] (b : free ι ≅ M.over U)
    (hV : V ≤ U) (hW : W ≤ V) (x : M.val.obj (op V)) (j : ι) :
    (frameBasis b (hW.trans hV)).repr (M.val.map (homOfLE hW).op x) j =
      S.obj.map (homOfLE hW).op ((frameBasis b hV).repr x j) :=
  basis_repr_semilinear (frameBasis b hV) (frameBasis b (hW.trans hV))
    (M.val.restrictₛₗ (homOfLE hW).op) (frameBasis_restrict b hV hW) x j

section FrameChanges

variable {X : TopCat.{0}} {S : X.Sheaf CommRingCat.{0}}
  {M : SheafOfModules.{0} ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj S)}
  {U U' U'' V W : Opens X} {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

private def frameChange (b : free ι ≅ M.over U) (c : free κ ≅ M.over U')
    (h : W ≤ U) (k : W ≤ U') : Matrix ι κ (S.obj.obj (op W)) :=
  let e : Module.Basis ι (S.obj.obj (op W)) (M.val.obj (op W)) := frameBasis b h
  e.toMatrix (frameBasis c k)

private theorem frameChange_self [DecidableEq ι] (b : free ι ≅ M.over U) (h : W ≤ U) :
    frameChange (S := S) b b h h = 1 :=
  Module.Basis.toMatrix_self (R := S.obj.obj (op W)) (frameBasis b h)

private theorem frameChange_mul (b : free ι ≅ M.over U) (c : free κ ≅ M.over U')
    (d : free κ' ≅ M.over U'') (h : W ≤ U) (k : W ≤ U') (l : W ≤ U'') :
    frameChange (S := S) b c h k * frameChange (S := S) c d k l =
      frameChange (S := S) b d h l :=
  Module.Basis.toMatrix_mul_toMatrix (R := S.obj.obj (op W))
    (frameBasis b h) (frameBasis c k) (frameBasis d l)

private theorem frameChange_restrict (b : free ι ≅ M.over U) (c : free κ ≅ M.over U')
    (h : V ≤ U) (k : V ≤ U') (l : W ≤ V) :
    (frameChange (S := S) b c h k).map (S.obj.map (homOfLE l).op).hom =
      frameChange (S := S) b c (l.trans h) (l.trans k) := by
  apply Matrix.ext
  intro i j
  change S.obj.map (homOfLE l).op ((frameBasis b h).repr (frameBasis c k j) i) =
    (frameBasis b (l.trans h)).repr (frameBasis c (l.trans k) j) i
  erw [← frameBasis_repr_restrict b h l, frameBasis_restrict c k l]

end FrameChanges

private theorem map_kronecker {A B ι κ ι' κ' : Type} [Semiring A] [Semiring B]
    (f : A →+* B) (P : Matrix ι κ A) (Q : Matrix ι' κ' A) :
    (P ⊗ₖ Q).map f = P.map f ⊗ₖ Q.map f := by
  apply Matrix.ext
  intro i j
  exact f.map_mul _ _

section Analytification

variable {R : Over (Spec (.of ℂ))}

private abbrev analytificationAdjunction (R : Over (Spec (.of ℂ))) :=
  pullbackPushforwardAdjunction (F := Opens.map (complexPointToScheme R))
    (J := Opens.grothendieckTopology R.left.toTopCat)
    (K := Opens.grothendieckTopology (complexPoints R)) (complexAnalytificationRingMap R)

private def analyticFrame {M : R.left.Modules} {U : R.left.Opens} {ι : Type}
    (b : free ι ≅ M.over U) :
    free ι ≅ ((complexModuleAnalytification R).obj M).over (complexZariskiOpen R U) :=
  pullbackFreeOverIso (complexAnalytificationRingMap R) U b (Iso.refl _)

private theorem unit_frameBasis {M : R.left.Modules} {U V : R.left.Opens} {ι : Type} [Fintype ι]
    (b : free ι ≅ M.over U) (h : V ≤ U) (j : ι) :
    ((analytificationAdjunction R).unit.app M).val.app (op V) (frameBasis b h j) =
      frameBasis (analyticFrame b) (complexZariskiOpen_mono R h) j := by
  unfold frameBasis
  erw [freeSectionsBasis_apply b (op (Over.mk (homOfLE h))) j,
    freeSectionsBasis_apply (analyticFrame b)
      (op (Over.mk (homOfLE (complexZariskiOpen_mono R h)))) j]
  have ht := (pullbackFreeOverIso_ι_apply (complexAnalytificationRingMap R) b (Iso.refl _)
    (homOfLE h) j).symm
  rw [Iso.refl_hom, Adjunction.homEquiv_id] at ht
  exact ht

private theorem unit_frameBasis_repr {M : R.left.Modules} {U V : R.left.Opens} {ι : Type}
    [Fintype ι] (b : free ι ≅ M.over U) (h : V ≤ U) (x : M.val.obj (op V)) (j : ι) :
    (frameBasis (analyticFrame b) (complexZariskiOpen_mono R h)).repr
        (((analytificationAdjunction R).unit.app M).val.app (op V) x) j =
      complexAnalytification R V ((frameBasis b h).repr x j) := by
  let unitAt := ((analytificationAdjunction R).unit.app M).val.app (op V)
  let l : M.val.obj (op V) →ₛₗ[complexAnalytification R V]
      ((complexModuleAnalytification R).obj M).val.obj (op (complexZariskiOpen R V)) :=
    { toFun := unitAt
      map_add' := map_add unitAt.hom
      map_smul' := unitAt.hom.map_smul }
  exact basis_repr_semilinear (frameBasis b h)
    (frameBasis (analyticFrame b) (complexZariskiOpen_mono R h)) l (unit_frameBasis b h) x j

private theorem frameChange_analytic {M : R.left.Modules} {U U' W : R.left.Opens}
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : free ι ≅ M.over U) (c : free κ ≅ M.over U')
    (h : W ≤ U) (k : W ≤ U') :
    (frameChange (S := R.left.sheaf) b c h k).map (complexAnalytification R W) =
      frameChange (S := complexHolomorphicSheaf R) (analyticFrame b) (analyticFrame c)
        (complexZariskiOpen_mono R h) (complexZariskiOpen_mono R k) := by
  apply Matrix.ext
  intro i j
  change complexAnalytification R W ((frameBasis b h).repr (frameBasis c k j) i) =
    (frameBasis (analyticFrame b) (complexZariskiOpen_mono R h)).repr
      (frameBasis (analyticFrame c) (complexZariskiOpen_mono R k) j) i
  erw [← unit_frameBasis_repr b h, unit_frameBasis c k]

end Analytification

section HomCocycle

variable {R : Over (Spec (.of ℂ))} {E E' : R.left.Modules} {A : Type}
  {U : A → R.left.Opens} {I J : A → Type} [∀ a, Fintype (I a)] [∀ a, Fintype (J a)]
  (b : ∀ a, free (I a) ≅ E.over (U a)) (c : ∀ a, free (J a) ≅ E'.over (U a))

/-- Change the source and target coordinates of a morphism matrix from chart `d` to chart `a`
on a common subopen, with columns stacked by `Matrix.vec`. -/
def regularHomFrameChange (a d : A) {W : R.left.Opens} (ha : W ≤ U a) (hd : W ≤ U d) :
    Matrix (I a × J a) (I d × J d) Γ(R.left, W) :=
  (frameChange (S := R.left.sheaf) (b d) (b a) hd ha)ᵀ ⊗ₖ
    frameChange (S := R.left.sheaf) (c a) (c d) ha hd

private theorem homChange_restrict (a d : A) {V W : R.left.Opens}
    (ha : V ≤ U a) (hd : V ≤ U d) (h : W ≤ V) :
    regularMatrixRestrict h (regularHomFrameChange b c a d ha hd) =
      regularHomFrameChange b c a d (h.trans ha) (h.trans hd) := by
  unfold regularMatrixRestrict regularHomFrameChange
  erw [map_kronecker, transpose_map, frameChange_restrict (S := R.left.sheaf) (b d) (b a) hd ha h,
    frameChange_restrict (S := R.left.sheaf) (c a) (c d) ha hd h]
  rfl

private theorem regularHomCocycle [∀ a, DecidableEq (I a)] [∀ a, DecidableEq (J a)] :
    IsRegularMatrixCocycle U (fun a d ↦ regularHomFrameChange b c a d inf_le_left inf_le_right) := by
  constructor
  · intro a
    change regularHomFrameChange b c a a inf_le_left inf_le_right = 1
    unfold regularHomFrameChange
    erw [frameChange_self (S := R.left.sheaf) (b a) inf_le_left,
      frameChange_self (S := R.left.sheaf) (c a) inf_le_left, transpose_one,
      one_kronecker_one]
  · intro a d e
    rw [homChange_restrict, homChange_restrict, homChange_restrict]
    unfold regularHomFrameChange
    erw [← mul_kronecker_mul, ← transpose_mul,
      frameChange_mul (S := R.left.sheaf) (b e) (b d) (b a) _ _ _,
      frameChange_mul (S := R.left.sheaf) (c a) (c d) (c e) _ _ _]

variable (ψ : (complexModuleAnalytification R).obj E ⟶ (complexModuleAnalytification R).obj E')

private def analyticHomMatrix [∀ a, DecidableEq (I a)] (a : A)
    {W : Opens (complexPoints R)} (h : W ≤ complexZariskiOpen R (U a)) :
    Matrix (J a) (I a) (complexHolomorphicSections R W) :=
  LinearMap.toMatrix (R := complexHolomorphicSections R W)
    (frameBasis (analyticFrame (b a)) h) (frameBasis (analyticFrame (c a)) h)
    (ψ.val.app (op W)).hom

set_option maxRecDepth 1024 in
private theorem analyticHomMatrix_restrict [∀ a, DecidableEq (I a)] (a : A)
    {V W : Opens (complexPoints R)} (h : V ≤ complexZariskiOpen R (U a)) (k : W ≤ V) :
    (analyticHomMatrix b c ψ a h).map (complexHolomorphicRestrict (homOfLE k)) =
      analyticHomMatrix b c ψ a (k.trans h) := by
  apply Matrix.ext
  intro i j
  let x := frameBasis (analyticFrame (b a)) h j
  have hn := PresheafOfModules.naturality_apply ψ.val (homOfLE k).op x
  dsimp only [Matrix.map_apply, analyticHomMatrix]
  erw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change (complexHolomorphicRings R).obj.map (homOfLE k).op
      ((frameBasis (analyticFrame (c a)) h).repr (ψ.val.app (op V) x) i) =
    (frameBasis (analyticFrame (c a)) (k.trans h)).repr
      (ψ.val.app (op W) (frameBasis (analyticFrame (b a)) (k.trans h) j)) i
  erw [← frameBasis_repr_restrict (analyticFrame (c a)) h k, ← hn]
  dsimp only [x]
  erw [frameBasis_restrict (analyticFrame (b a)) h k]

private theorem holomorphicHomCocycle [∀ a, DecidableEq (I a)] :
    IsHolomorphicCocycleSection R U (fun a d ↦ regularHomFrameChange b c a d inf_le_left inf_le_right)
      (fun a ↦ (analyticHomMatrix b c ψ a le_rfl).vec) := by
  classical
  intro a d
  let W := U a ⊓ U d
  let ha : W ≤ U a := inf_le_left
  let hd : W ≤ U d := inf_le_right
  let ka := complexZariskiOpen_mono R ha
  let kd := complexZariskiOpen_mono R hd
  change ((analyticHomMatrix b c ψ a le_rfl).map (complexHolomorphicRestrict (homOfLE ka))).vec =
    (regularHomFrameChange b c a d ha hd).map (complexAnalytification R W) *ᵥ
      ((analyticHomMatrix b c ψ d le_rfl).map (complexHolomorphicRestrict (homOfLE kd))).vec
  erw [analyticHomMatrix_restrict b c ψ a le_rfl ka,
    analyticHomMatrix_restrict b c ψ d le_rfl kd]
  unfold regularHomFrameChange
  erw [map_kronecker, transpose_map, frameChange_analytic (b d) (b a) hd ha,
    frameChange_analytic (c a) (c d) ha hd, kronecker_mulVec_vec, transpose_transpose]
  apply congrArg Matrix.vec
  unfold analyticHomMatrix frameChange
  symm
  apply basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix

end HomCocycle

section CommonFrames

variable {X : Scheme.{0}} {E E' : X.Modules}

private def restrictFrame {U W : X.Opens} {d : ℕ} (b : free (Fin d) ≅ E.over U) (h : W ≤ U) :
    free (Fin d) ≅ E.over W := by
  let i : W ⟶ U := homOfLE h
  let G := overMap X.ringCatSheaf i
  exact mapFreeIso G (Fin d) (overMapUnitIso (R := X.ringCatSheaf) i).symm ≪≫
    G.mapIso b ≪≫ (overFunctorMap X.ringCatSheaf i).app E

private def CommonTrivializingOpen (E E' : X.Modules) (U : X.Opens) : Prop :=
  ∃ (m n : ℕ), Nonempty (free (Fin m) ≅ E.over U) ∧ Nonempty (free (Fin n) ≅ E'.over U)

private theorem commonTrivializingOpen_basis (hE : IsFiniteLocallyFreeModule E)
    (hE' : IsFiniteLocallyFreeModule E') (x : X) (O : X.Opens) (hxO : x ∈ O) :
    ∃ W, CommonTrivializingOpen E E' W ∧ x ∈ W ∧ W ≤ O := by
  obtain ⟨U, hxU, m, ⟨b⟩⟩ := hE x
  obtain ⟨V, hxV, n, ⟨c⟩⟩ := hE' x
  let W := O ⊓ U ⊓ V
  exact ⟨W, ⟨m, n, ⟨restrictFrame b (inf_le_left.trans inf_le_right)⟩,
    ⟨restrictFrame c inf_le_right⟩⟩, ⟨⟨hxO, hxU⟩, hxV⟩, inf_le_left.trans inf_le_left⟩

end CommonFrames

section LocalLifts

variable {R : Over (Spec (.of ℂ))} {E E' : R.left.Modules} {U : R.left.Opens}
  {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem unit_injective_of_frame [Smooth R.hom] (b : free ι ≅ E.over U) :
    Function.Injective (((analytificationAdjunction R).unit.app E).val.app (op U)) := by
  intro x y heq
  apply (frameBasis b le_rfl).ext_elem_iff.mpr
  intro j
  apply complexAnalytification_injective R U
  erw [← unit_frameBasis_repr b le_rfl x j, ← unit_frameBasis_repr b le_rfl y j, heq]

private def algebraicHomMap [DecidableEq ι] (b : free ι ≅ E.over U) (c : free κ ≅ E'.over U)
    (w : ι × κ → Γ(R.left, U)) : Γ(E, U) →ₗ[Γ(R.left, U)] Γ(E', U) :=
  Matrix.toLin (R := Γ(R.left, U)) (frameBasis b le_rfl) (frameBasis c le_rfl)
    (fun i j ↦ w (j, i))

set_option maxRecDepth 1024 in
private theorem unit_algebraicHomMap [DecidableEq ι] (b : free ι ≅ E.over U)
    (c : free κ ≅ E'.over U)
    (ψ : (complexModuleAnalytification R).obj E ⟶ (complexModuleAnalytification R).obj E')
    (w : ι × κ → Γ(R.left, U))
    (hw : ∀ (i : κ) (j : ι), complexAnalytification R U (w (j, i)) =
      (frameBasis (analyticFrame c) le_rfl).repr
        (ψ.val.app (op (complexZariskiOpen R U)) (frameBasis (analyticFrame b) le_rfl j)) i)
    (x : Γ(E, U)) :
    ((analytificationAdjunction R).unit.app E').val.app (op U) (algebraicHomMap b c w x) =
      ((analytificationAdjunction R).homEquiv _ _ ψ).val.app (op U) x := by
  let adj := analytificationAdjunction R
  let f := ((adj.unit.app E').val.app (op U)).hom.comp (algebraicHomMap b c w)
  let g := ((adj.homEquiv _ _ ψ).val.app (op U)).hom
  have hfg : f = g := by
    apply (frameBasis b le_rfl).ext
    intro j
    have hψ : g (frameBasis b le_rfl j) =
        ψ.val.app (op (complexZariskiOpen R U)) (frameBasis (analyticFrame b) le_rfl j) := by
      dsimp only [g]
      rw [Adjunction.homEquiv_apply]
      exact congrArg (fun y ↦ ψ.val.app (op (complexZariskiOpen R U)) y)
        (unit_frameBasis b le_rfl j)
    apply (frameBasis (analyticFrame c) le_rfl).ext_elem_iff.mpr
    intro i
    erw [hψ, ← hw i j]
    change (frameBasis (analyticFrame c) le_rfl).repr
        ((adj.unit.app E').val.app (op U) (algebraicHomMap b c w (frameBasis b le_rfl j))) i = _
    erw [unit_frameBasis_repr c le_rfl]
    have hm := LinearMap.toMatrix_toLin (R := Γ(R.left, U)) (frameBasis b le_rfl)
      (frameBasis c le_rfl) (fun i j ↦ w (j, i))
    have hij := congrArg (fun M : Matrix κ ι Γ(R.left, U) ↦ M i j) hm
    erw [LinearMap.toMatrix_apply] at hij
    exact congrArg (complexAnalytification R U) hij
  exact DFunLike.congr_fun hfg x

end LocalLifts

set_option maxRecDepth 1024 in
/-- The proper comparison of global sections for regular matrix cocycles implies algebraization
of morphisms between analytified finite locally free modules. -/
theorem properAnalyticLocallyFreeHomAlgebraization_of_cocycleSections
    (hH0 : ProperAlgebraicCocycleSectionsStatement) :
    ProperAnalyticLocallyFreeHomAlgebraizationStatement := by
  classical
  intro R _ _ E E' hE hE' ψ
  let P := CommonTrivializingOpen E E'
  let A := {V : R.left.Opens // P V}
  let U : A → R.left.Opens := Subtype.val
  have hP := commonTrivializingOpen_basis hE hE'
  have hCov : ⨆ a, U a = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨V, hV, hxV, _⟩ := hP x ⊤ trivial
    exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩
  have hFrame (a : A) : ∃ (m n : ℕ),
      Nonempty (free (Fin m) ≅ E.over (U a)) ∧ Nonempty (free (Fin n) ≅ E'.over (U a)) := a.2
  choose m n hb hc using hFrame
  let b (a : A) := (hb a).some
  let c (a : A) := (hc a).some
  let g (a d : A) := regularHomFrameChange b c a d inf_le_left inf_le_right
  let v (a : A) := (analyticHomMatrix b c ψ a le_rfl).vec
  obtain ⟨w, hw⟩ := hH0 R A U hCov (fun a ↦ Fin (m a) × Fin (n a)) g
    (regularHomCocycle b c) v (holomorphicHomCocycle b c ψ)
  let θ (V : R.left.Opens) (hV : P V) : Γ(E, V) →ₗ[Γ(R.left, V)] Γ(E', V) :=
    algebraicHomMap (b ⟨V, hV⟩) (c ⟨V, hV⟩) (w ⟨V, hV⟩)
  let adj := analytificationAdjunction R
  let ψ' := adj.homEquiv _ _ ψ
  have hθ (V : R.left.Opens) (hV : P V) (x : Γ(E, V)) :
      (adj.unit.app E').val.app (op V) (θ V hV x) = ψ'.val.app (op V) x := by
    let a : A := ⟨V, hV⟩
    refine unit_algebraicHomMap (b a) (c a) ψ (w a) ?_ x
    intro i j
    have hij := hw a (j, i)
    change complexAnalytification R V (w a (j, i)) =
      analyticHomMatrix b c ψ a le_rfl i j at hij
    unfold analyticHomMatrix at hij
    erw [LinearMap.toMatrix_apply] at hij
    exact hij
  have hCompat (V W : R.left.Opens) (hV : P V) (hW : P W) (h : W ≤ V) (x : Γ(E, V)) :
      E'.presheaf.map (homOfLE h).op (θ V hV x) =
        θ W hW (E.presheaf.map (homOfLE h).op x) := by
    apply unit_injective_of_frame (c ⟨W, hW⟩)
    let i := (homOfLE h).op
    change (adj.unit.app E').val.app (op W) (E'.val.map i (θ V hV x)) =
      (adj.unit.app E').val.app (op W) (θ W hW (E.val.map i x))
    erw [PresheafOfModules.naturality_apply (adj.unit.app E').val i (θ V hV x),
      hθ V hV x, hθ W hW (E.val.map i x), PresheafOfModules.naturality_apply ψ'.val i x]
    rfl
  obtain ⟨φ, hφ⟩ := Langlands.Scheme.Modules.BasisHomGluing.exists_hom_of_basis hP θ hCompat
  have hcomp : φ ≫ adj.unit.app E' = ψ' := by
    apply Langlands.Scheme.Modules.BasisHomGluing.hom_ext_of_basis hP
    intro V hV
    ext x
    change (adj.unit.app E').val.app (op V) (φ.app V x) = ψ'.val.app (op V) x
    erw [hφ V hV x, hθ V hV x]
  refine ⟨φ, (adj.homEquiv _ _).injective ?_⟩
  rw [Adjunction.homEquiv_apply]
  exact (adj.unit.naturality φ).symm.trans hcomp

end Langlands.Cohomology.ArtinComparison
