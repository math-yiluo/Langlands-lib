import Langlands.AbelianScheme.LieRationalBaseChange
import Langlands.AbelianScheme.LieBaseChangeNaturalityProof
import Langlands.Shimura.PEL.LieDeterminantBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # The relative determinant locus of an actual order action -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace Langlands.AbelianScheme

variable {S T : Scheme.{u}} (B : AbelianScheme S)
    {O : Type v} [Ring O] (a : O →+* End B)
    {σ : Type w} [Fintype σ] (x : σ → O)

private theorem lieCover_top :
    (⨆ k, (lieFiniteLocalBasisData B).X k) = ⊤ := by
  have h := (lieFiniteLocalBasisData B).coversTop
  rwa [_root_.Opens.coversTop_iff, TopologicalSpace.IsOpenCover] at h

set_option maxHeartbeats 600000 in
private theorem coefficient_exists (d : σ →₀ ℕ) :
    ∃ c : Γ(S, ⊤), ∀ (U : S.Opens) (I : Type u) [Fintype I]
      (e : SheafOfModules.free (R := S.ringCatSheaf.over U) I ≅ B.Lie.over U) (V : Over U),
      (S.presheaf.map (homOfLE (le_top (a := V.left))).op).hom c =
        (lieSectionDeterminant B a e x V).coeff d := by
  let W := (lieFiniteLocalBasisData B).X
  let e₀ := lieFiniteLocalBasisTrivialization B
  let p := fun k => lieSectionDeterminant B a (e₀ k) x (Over.mk (𝟙 (W k)))
  have hrestrict (k : (lieFiniteLocalBasisData B).I) {V : S.Opens} (j : V ⟶ W k) :
      (S.presheaf.map j.op).hom ((p k).coeff d) =
        (lieSectionDeterminant B a (e₀ k) x (Over.mk j)).coeff d := by
    have he := lieSectionDeterminant_restrict B a (e₀ k) x
      (Over.homMk j : Over.mk j ⟶ Over.mk (𝟙 (W k)))
    exact (MvPolynomial.coeff_map (S.presheaf.map j.op).hom (p k) d).symm.trans
      (congrArg (fun q : MvPolynomial σ Γ(S, V) => q.coeff d) he)
  have hcompatible : TopCat.Presheaf.IsCompatible S.presheaf W (fun k => (p k).coeff d) := by
    intro i j
    change (S.presheaf.map (homOfLE (inf_le_left (b := W j))).op).hom ((p i).coeff d) =
      (S.presheaf.map (homOfLE (inf_le_right (a := W i))).op).hom ((p j).coeff d)
    exact (hrestrict i _).trans ((congrArg (fun q : MvPolynomial σ Γ(S, W i ⊓ W j) => q.coeff d)
      (lieSectionDeterminant_overlap B a (e₀ i) (e₀ j) x
        (homOfLE inf_le_left) (homOfLE inf_le_right))).trans (hrestrict j _).symm)
  obtain ⟨c, hc, _⟩ := S.sheaf.existsUnique_gluing' W ⊤ (fun _ => homOfLE le_top)
    (lieCover_top B).ge (fun k => (p k).coeff d) hcompatible
  refine ⟨c, ?_⟩
  intro U I _ e V
  let j := fun k => (homOfLE inf_le_left : V.left ⊓ W k ⟶ V.left)
  apply S.sheaf.eq_of_locally_eq' (fun k => V.left ⊓ W k) V.left j
  · intro y hy
    have hy' : y ∈ ⨆ k, W k := by rw [lieCover_top B]; trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hy'
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hy, hk⟩
  · intro k
    let l : V.left ⊓ W k ⟶ W k := homOfLE inf_le_right
    have hcomp : (S.presheaf.map (homOfLE (le_top (a := V.left))).op) ≫
          S.presheaf.map (j k).op =
        (S.presheaf.map (homOfLE (le_top (a := W k))).op) ≫ S.presheaf.map l.op := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
    have he := lieSectionDeterminant_restrict B a e x
      (Over.homMk (j k) : Over.mk (j k ≫ V.hom) ⟶ V)
    have hchart := lieSectionDeterminant_overlap B a (e₀ k) e x l (j k ≫ V.hom)
    calc
      _ = (S.presheaf.map l.op).hom ((S.presheaf.map (homOfLE le_top).op).hom c) :=
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomp) c
      _ = (S.presheaf.map l.op).hom ((p k).coeff d) :=
        congrArg (S.presheaf.map l.op).hom (hc k)
      _ = (lieSectionDeterminant B a (e₀ k) x (Over.mk l)).coeff d := hrestrict k l
      _ = (lieSectionDeterminant B a e x (Over.mk (j k ≫ V.hom))).coeff d :=
        congrArg (fun q : MvPolynomial σ Γ(S, V.left ⊓ W k) => q.coeff d) hchart
      _ = _ := (congrArg (fun q : MvPolynomial σ Γ(S, V.left ⊓ W k) => q.coeff d) he).symm.trans
        (MvPolynomial.coeff_map (S.presheaf.map (j k).op).hom (lieSectionDeterminant B a e x V) d)

/-- The global section obtained by gluing a coefficient of the local Lie determinants. -/
def lieDeterminantCoefficient (d : σ →₀ ℕ) : Γ(S, ⊤) :=
  (coefficient_exists B a x d).choose

/-- The global coefficient restricts to the corresponding coefficient on every finite Lie chart. -/
theorem lieDeterminantCoefficient_restrict (d : σ →₀ ℕ)
    {U : S.Opens} {I : Type u} [Fintype I]
    (e : SheafOfModules.free (R := S.ringCatSheaf.over U) I ≅ B.Lie.over U) (V : Over U) :
    (S.presheaf.map (homOfLE (le_top (a := V.left))).op).hom (lieDeterminantCoefficient B a x d) =
      (lieSectionDeterminant B a e x V).coeff d :=
  (coefficient_exists B a x d).choose_spec U I e V

private theorem restrict_appTop (f : T ⟶ S) (U : S.Opens) (c : Γ(S, ⊤)) :
    (T.presheaf.map (homOfLE (le_top (a := f ⁻¹ᵁ U))).op).hom (f.appTop.hom c) =
      (f.app U).hom ((S.presheaf.map (homOfLE (le_top (a := U))).op).hom c) :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.naturality (homOfLE le_top).op).symm) c

set_option maxHeartbeats 600000 in
/-- Each global determinant coefficient is natural for actual pullback. -/
theorem lieDeterminantCoefficient_baseChange (f : T ⟶ S) (d : σ →₀ ℕ) :
    f.appTop.hom (lieDeterminantCoefficient B a x d) =
      lieDeterminantCoefficient ((baseChange f).obj B) (baseChangeOrderAction f B a) x d := by
  let W := (lieFiniteLocalBasisData B).X
  apply T.sheaf.eq_of_locally_eq' (fun k => f ⁻¹ᵁ W k) ⊤ (fun _ => homOfLE le_top)
  · intro y _
    have hy : f.base y ∈ ⨆ k, W k := by rw [lieCover_top B]; trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hk⟩
  · intro k
    let e := lieFiniteLocalBasisTrivialization B k
    let V := Over.mk (𝟙 (W k))
    let e' := lieBaseChangeChart f B e
    let V' := Over.mk ((TopologicalSpace.Opens.map f.base).map V.hom)
    have hn (z : O) :
        (Scheme.Modules.pullback f).map (lieOrderAction B a z).asHom ≫ (lieBaseChangeIso f B).hom =
          (lieBaseChangeIso f B).hom ≫
            (lieOrderAction ((baseChange f).obj B) (baseChangeOrderAction f B a) z).asHom := by
      change (Scheme.Modules.pullback f).map (lieMap (a z).asHom) ≫ (lieBaseChangeIso f B).hom =
        (lieBaseChangeIso f B).hom ≫ lieMap ((baseChange f).map (a z).asHom)
      exact lieMap_baseChange_of_naturality f (lieBaseChangeNaturalityStatements S).1 (a z).asHom
    have hp := lieSectionDeterminant_baseChange_of_intertwine f B a hn e x V
    calc
      _ = (f.app (W k)).hom
          ((S.presheaf.map (homOfLE le_top).op).hom (lieDeterminantCoefficient B a x d)) :=
        restrict_appTop f (W k) _
      _ = (f.app (W k)).hom ((lieSectionDeterminant B a e x V).coeff d) :=
        congrArg (f.app (W k)).hom (lieDeterminantCoefficient_restrict B a x d e V)
      _ = (lieSectionDeterminant ((baseChange f).obj B) (baseChangeOrderAction f B a) e' x V').coeff d :=
        (MvPolynomial.coeff_map (f.app (W k)).hom (lieSectionDeterminant B a e x V) d).symm.trans
          (congrArg (fun q : MvPolynomial σ Γ(T, f ⁻¹ᵁ W k) => q.coeff d) hp)
      _ = _ := (lieDeterminantCoefficient_restrict _ _ x d e' V').symm

/-- The actual Lie action has the prescribed polynomial on every finite free chart. -/
def LieDeterminantCondition (q : MvPolynomial σ Γ(S, ⊤)) : Prop :=
  ∀ (U : S.Opens) (I : Type u) [Fintype I]
    (e : SheafOfModules.free (R := S.ringCatSheaf.over U) I ≅ B.Lie.over U) (V : Over U),
    lieSectionDeterminant B a e x V =
      MvPolynomial.map (S.presheaf.map (homOfLE (le_top (a := V.left))).op).hom q

theorem lieDeterminantCondition_iff (q : MvPolynomial σ Γ(S, ⊤)) :
    LieDeterminantCondition B a x q ↔ ∀ d, lieDeterminantCoefficient B a x d = q.coeff d := by
  constructor
  · intro h d
    let W := (lieFiniteLocalBasisData B).X
    apply S.sheaf.eq_of_locally_eq' W ⊤ (fun _ => homOfLE le_top) (lieCover_top B).ge
    intro k
    let e := lieFiniteLocalBasisTrivialization B k
    let V := Over.mk (𝟙 (W k))
    exact (lieDeterminantCoefficient_restrict B a x d e V).trans
      ((congrArg (fun p : MvPolynomial σ Γ(S, W k) => p.coeff d) (h _ _ e V)).trans
        (MvPolynomial.coeff_map (S.presheaf.map (homOfLE le_top).op).hom q d))
  · intro h U I _ e V
    ext d
    rw [← lieDeterminantCoefficient_restrict B a x d e V, h, MvPolynomial.coeff_map]

private theorem ofIdealTop_le_ker_iff (f : T ⟶ S) (J : Ideal Γ(S, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop J ≤ f.ker ↔ J ≤ RingHom.ker f.appTop.hom := by
  constructor
  · intro h c hc
    rw [RingHom.mem_ker]
    apply T.sheaf.eq_of_locally_eq' (fun U : S.affineOpens => f ⁻¹ᵁ U.1) ⊤
      (fun _ => homOfLE le_top)
    · intro y _
      obtain ⟨_, ⟨U, hU, rfl⟩, hy, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (f y)) isOpen_univ
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hy⟩
    · intro U
      have hU := f.ideal_ker_le U (h U (Ideal.mem_map_of_mem _ hc))
      change (T.presheaf.map (homOfLE (le_top (a := f ⁻¹ᵁ U.1))).op).hom (f.appTop.hom c) =
        (T.presheaf.map (homOfLE (le_top (a := f ⁻¹ᵁ U.1))).op).hom 0
      rw [restrict_appTop, map_zero]
      exact RingHom.mem_ker.mp hU
  · intro h
    apply Scheme.IdealSheafData.le_ofIdeals_iff.mpr
    intro U
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap]
    intro c hc
    rw [Ideal.mem_comap, RingHom.mem_ker, ← restrict_appTop, RingHom.mem_ker.mp (h hc), map_zero]

/-- The closed subscheme cutting out the prescribed determinant of the actual order action. -/
def relativeLieDeterminantLocus (q : MvPolynomial σ Γ(S, ⊤)) : Over S :=
  Over.mk (Scheme.IdealSheafData.ofIdealTop
    (Ideal.span (Set.range fun d => lieDeterminantCoefficient B a x d - q.coeff d))).subschemeι

instance relativeLieDeterminantLocus_isClosedImmersion (q : MvPolynomial σ Γ(S, ⊤)) :
    IsClosedImmersion (relativeLieDeterminantLocus B a x q).hom :=
  inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.subschemeι _))

/-- Factorization of every test map is equivalent to the prescribed determinant condition
on the actual pullback. -/
theorem relativeLieDeterminantLocus_nonempty_iff (q : MvPolynomial σ Γ(S, ⊤)) (F : Over S) :
    Nonempty (F ⟶ relativeLieDeterminantLocus B a x q) ↔
      LieDeterminantCondition ((baseChange F.hom).obj B) (baseChangeOrderAction F.hom B a) x
        (MvPolynomial.map F.hom.appTop.hom q) := by
  let J := Ideal.span (Set.range fun d => lieDeterminantCoefficient B a x d - q.coeff d)
  let Z := Scheme.IdealSheafData.ofIdealTop J
  have hfactor : Nonempty (F ⟶ relativeLieDeterminantLocus B a x q) ↔ Z ≤ F.hom.ker := by
    constructor
    · rintro ⟨g⟩
      rw [← Over.w g, ← Scheme.IdealSheafData.ker_subschemeι Z]
      exact g.left.le_ker_comp Z.subschemeι
    · intro h
      have h' : Z.subschemeι.ker ≤ F.hom.ker := by
        rwa [Scheme.IdealSheafData.ker_subschemeι]
      exact ⟨Over.homMk (IsClosedImmersion.lift Z.subschemeι F.hom h')
        (IsClosedImmersion.lift_fac Z.subschemeι F.hom h')⟩
  rw [hfactor, ofIdealTop_le_ker_iff, lieDeterminantCondition_iff]
  change J ≤ _ ↔ _
  dsimp only [J]
  rw [Ideal.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero,
    lieDeterminantCoefficient_baseChange, MvPolynomial.coeff_map]

#print axioms lieCover_top
#print axioms coefficient_exists
#print axioms lieDeterminantCoefficient_restrict
#print axioms restrict_appTop
#print axioms lieDeterminantCoefficient_baseChange
#print axioms lieDeterminantCondition_iff
#print axioms ofIdealTop_le_ker_iff
#print axioms relativeLieDeterminantLocus_isClosedImmersion
#print axioms relativeLieDeterminantLocus_nonempty_iff

end Langlands.AbelianScheme
