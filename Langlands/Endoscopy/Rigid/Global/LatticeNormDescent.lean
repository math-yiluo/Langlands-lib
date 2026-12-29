import Langlands.Endoscopy.Rigid.Global.NormImageTransition
import Langlands.ClassFieldTheory.Global.LatticeNormExtension
import Langlands.ClassFieldTheory.Global.IdeleClassNormGaloisProductProof

/-! # Lattice norms in towers of splitting fields -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.GeometricAdeles

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.ClassFieldTheory.Global
open LevelFirst

universe u

variable {F : Type u} [Field F] [NumberField F]
  (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]
  {X : Type u} [AddCommGroup X]
  (A : Gal(AlgebraicClosure F/F) →* Module.End ℤ X)

local notation "Ω" => AlgebraicClosure F

/-- The lattice norm at a fixed splitting field, written on arbitrary functions. -/
def splitNorm (v : X → IdeleClasses E) (x : X) : IdeleClasses E :=
  ∏ g : Gal(E/F), relativeIdeleClassAut F E g (v (A (g.liftNormal Ω)⁻¹ x))

omit [IsGalois F E] in
theorem continuous_splitNorm : Continuous (splitNorm E A) :=
  continuous_pi fun _ => continuous_finsetProd _ fun g _ =>
    (continuous_relativeIdeleClassAut F E g).comp (continuous_apply _)

omit [IsGalois F E] in
theorem splitNorm_pow (v : X → IdeleClasses E) (n : ℕ) :
    splitNorm E A (v ^ n) = splitNorm E A v ^ n := by
  funext x
  simp only [splitNorm, Pi.pow_apply, map_pow, Finset.prod_pow]

omit [NumberField F] [NumberField E] in
private theorem act_eq_of_restrict (hA : ∀ g ∈ E.fixingSubgroup, A g = 1)
    {g h : Gal(Ω/F)} (he : AlgEquiv.restrictNormalHom E g = AlgEquiv.restrictNormalHom E h) :
    A g = A h := by
  have hm : g⁻¹ * h ∈ E.fixingSubgroup := by
    rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  calc
    A g = A g * A (g⁻¹ * h) := by rw [hA _ hm, mul_one]
    _ = A h := by rw [← map_mul, mul_inv_cancel_left]

theorem splitNorm_equivariant (hA : ∀ g ∈ E.fixingSubgroup, A g = 1)
    (v : X → IdeleClasses E) (g : Gal(Ω/F)) (x : X) :
    splitNorm E A v (A g x) = classAction E g (splitNorm E A v x) := by
  let r := AlgEquiv.restrictNormalHom E (F := F) (K₁ := Ω)
  unfold splitNorm
  rw [map_prod]
  symm
  apply Fintype.prod_equiv (Equiv.mulLeft (r g))
  intro s
  have he : A ((r g * s).liftNormal Ω)⁻¹ * A g = A (s.liftNormal Ω)⁻¹ := by
    rw [← map_mul]
    apply act_eq_of_restrict E A hA
    change r _ = r _
    rw [map_mul, map_inv, map_inv,
      show r ((r g * s).liftNormal Ω) = r g * s from AlgEquiv.restrict_liftNormal _ _,
      show r (s.liftNormal Ω) = s from AlgEquiv.restrict_liftNormal _ _,
      mul_inv_rev, inv_mul_cancel_right]
  change relativeIdeleClassAut F E (r g) _ = relativeIdeleClassAut F E (r g * s)
    (v ((A ((r g * s).liftNormal Ω)⁻¹ * A g) x))
  rw [he, map_mul]
  rfl

variable (L : IntermediateField F (AlgebraicClosure F)) [NumberField L] [IsGalois F L]
  [Algebra E L] [IsScalarTower F E L] [IsScalarTower E L (AlgebraicClosure F)]

private def cosetMap (p : Gal(E/F) × Gal(L/E)) : Gal(L/F) :=
  (p.1.liftNormal Ω).restrictNormal L * p.2.restrictScalars F

omit [NumberField E] [NumberField L] in
private theorem restrict_cosetMap (s : Gal(E/F)) (t : Gal(L/E)) :
    AlgEquiv.restrictNormalHom E (cosetMap E L (s,t)) = s := by
  have ht : AlgEquiv.restrictNormalHom E (t.restrictScalars F) = 1 := by
    apply AlgEquiv.ext
    intro x
    apply (algebraMap E L).injective
    exact (AlgEquiv.restrictNormal_commutes (t.restrictScalars F) E x).trans (t.commutes x)
  change AlgEquiv.restrictNormalHom E (AlgEquiv.restrictNormalHom L (s.liftNormal Ω) * _) = _
  rw [map_mul, ht, mul_one, ← IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply]
  exact s.restrict_liftNormal Ω

private theorem tower_rank (K D M : Type u) [Field K] [Field D] [Field M]
    [Algebra K D] [Algebra D M] [Algebra K M] [IsScalarTower K D M] :
    Module.finrank K D * Module.finrank D M = Module.finrank K M :=
  Module.finrank_mul_finrank K D M

private theorem cosetMap_bijective : Function.Bijective (cosetMap E L) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨s, t⟩ ⟨u, v⟩ e
    have h := congrArg (AlgEquiv.restrictNormalHom E) e
    rw [restrict_cosetMap, restrict_cosetMap] at h
    subst u
    have he : t.restrictScalars F = v.restrictScalars F := mul_left_cancel e
    have : t = v := AlgEquiv.ext fun x => DFunLike.congr_fun he x
    rw [this]
  · have : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank,
      IsGalois.card_aut_eq_finrank, tower_rank]

omit [NumberField E] [NumberField L] in
private theorem act_cosetMap (hA : ∀ g ∈ E.fixingSubgroup, A g = 1)
    (A' : Gal(L/F) →* Module.End ℤ X)
    (hA' : ∀ g : Gal(Ω/F), A' (g.restrictNormal L) = A g) (s : Gal(E/F)) (t : Gal(L/E)) :
    A' (cosetMap E L (s,t))⁻¹ = A (s.liftNormal Ω)⁻¹ := by
  let r := AlgEquiv.restrictNormalHom L (F := F) (K₁ := Ω)
  let g := (cosetMap E L (s,t)).liftNormal Ω
  have hg : r g = cosetMap E L (s,t) := AlgEquiv.restrict_liftNormal _ _
  rw [← hg, ← map_inv, show A' (r g⁻¹) = A g⁻¹ from hA' _]
  apply act_eq_of_restrict E A hA
  rw [map_inv, map_inv, IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E L g, hg,
    restrict_cosetMap]
  exact congrArg Inv.inv (s.restrict_liftNormal Ω).symm

private theorem prod_coset (s : Gal(E/F)) (a : IdeleClasses L) :
    ∏ t : Gal(L/E), relativeIdeleClassAut F L (cosetMap E L (s,t)) a =
      ideleClassInclusion (relativeIdeleClassAut F E s
        (AdelicFunctoriality.ideleClassNorm (K := E) a)) := by
  have : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  let r := (s.liftNormal Ω).restrictNormal L
  have hr : AlgEquiv.restrictNormalHom E r = s :=
    (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E L (s.liftNormal Ω)).symm.trans
      (s.restrict_liftNormal Ω)
  have he (b : IdeleClasses E) : ideleClassInclusion (relativeIdeleClassAut F E s b) =
      relativeIdeleClassAut F L r (ideleClassInclusion b) := by
    rw [← hr, ideleClassInclusion_relativeIdeleClassAut]
  have hn : ideleClassInclusion (L := L) (AdelicFunctoriality.ideleClassNorm (K := E) a) =
      ∏ t : Gal(L/E), relativeIdeleClassAut E L t a := by
    convert ideleClassNormGaloisProduct E L a using 1
    apply Finset.prod_congr (by ext; simp)
    exact fun _ _ => rfl
  rw [he, hn, map_prod]
  apply Finset.prod_congr rfl
  intro t _
  change relativeIdeleClassAut F L (r * t.restrictScalars F) a = _
  rw [map_mul]
  rfl

/-- Grouping the lattice norm by cosets first takes the relative class norm. -/
theorem upClass_latticeClassNorm (hA : ∀ g ∈ E.fixingSubgroup, A g = 1)
    (A' : Gal(L/F) →* Module.End ℤ X)
    (hA' : ∀ g : Gal(Ω/F), A' (g.restrictNormal L) = A g)
    (v : Multiplicative X →* IdeleClasses L) (x : X) :
    upClass L (latticeClassNorm F L A' v x) =
      upClass E (splitNorm E A (fun z => AdelicFunctoriality.ideleClassNorm (K := E)
        (v (.ofAdd z))) x) := by
  rw [← upClass_inclusion (E := E) L]
  apply congrArg (upClass L)
  let w := fun g : Gal(L/F) => relativeIdeleClassAut F L g (v (.ofAdd (A' g⁻¹ x)))
  let e := Equiv.ofBijective _ (cosetMap_bijective E L)
  change ∏ g, w g = _
  rw [← Equiv.prod_comp e w, Fintype.prod_prod_type, splitNorm, map_prod]
  apply Finset.prod_congr rfl
  intro s _
  rw [← prod_coset]
  apply Finset.prod_congr rfl
  intro t _
  change relativeIdeleClassAut F L (cosetMap E L (s,t)) (v (.ofAdd
    (A' (cosetMap E L (s,t))⁻¹ x))) = _
  rw [act_cosetMap E A L hA A' hA']

end Langlands.Endoscopy.Rigid.Global.GeometricAdeles
