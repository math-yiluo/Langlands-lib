import Langlands.Ngo.CameralComparisonCenter
import Langlands.Ngo.CameralFactorization
import Langlands.Ngo.CameralRootRegular
import Langlands.Ngo.KostantCentralizerComponents
import Langlands.GroupScheme.Reductive.CenterExistenceProof
import Langlands.GroupScheme.StabilizerTransportProof
import Langlands.GroupScheme.Lie.BaseChange

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme Opposite
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj TensorProduct
universe u

namespace Langlands.Ngo.Cameral

private theorem all_of_surjective_components {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : Function.Surjective f.continuous.connectedComponentsMap)
    {U : Set X} (hU : IsClopen U) (h : ∀ y, f y ∈ U) (x : X) : x ∈ U := by
  obtain ⟨z, hz⟩ := hf (.mk x)
  obtain ⟨y, rfl⟩ := _root_.ConnectedComponents.surjective_coe z
  rw [Continuous.connectedComponentsMap_mk] at hz
  exact hU.connectedComponent_subset (h y) (_root_.ConnectedComponents.coe_eq_coe'.mp hz.symm)

private theorem zeroLocus_spec {R : CommRingCat.{u}} (h : R) {K : Type u} [Field K]
    (a : Spec (CommRingCat.of K) ⟶ Spec R) (s : Spec (CommRingCat.of K)) :
    a s ∈ PrimeSpectrum.zeroLocus ({h} : Set R) ↔ (Spec.preimage a).hom h = 0 := by
  conv_lhs => rw [← Spec.map_preimage a, Spec.map_apply]
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, PrimeSpectrum.comap_asIdeal]
  change (Spec.preimage a).hom h ∈ (s : PrimeSpectrum K).asIdeal ↔ _
  erw [Ideal.eq_bot_of_prime (I := (s : PrimeSpectrum K).asIdeal), Ideal.mem_bot]

private theorem sign_on_components {X Y : Scheme.{u}} [IsAffine X] (f : Y ⟶ X)
    (hf : Function.Surjective f.continuous.connectedComponentsMap)
    (F : ∀ R : CommRingCat.{u}, (Spec R ⟶ X) → R)
    (hn : ∀ {R S : CommRingCat.{u}} (u : R ⟶ S) (a : Spec R ⟶ X),
      F S (Spec.map u ≫ a) = u.hom (F R a))
    (hs : ∀ (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ X),
      (F _ a : K) ^ 2 = 1 ∧ (2 : K) ≠ 0)
    (hc : ∀ (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ Y), F _ (a ≫ f) = 1)
    (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ X) : F _ a = 1 := by
  let h := F _ X.isoSpec.inv
  let V (r : Γ(X, ⊤)) : Set X := X.isoSpec.hom ⁻¹' PrimeSpectrum.zeroLocus {r}
  have cl (r : Γ(X, ⊤)) : IsClosed (V r) :=
    (PrimeSpectrum.isClosed_zeroLocus _).preimage X.isoSpec.hom.continuous
  have he (L : Type u) [Field L] (q : Spec (CommRingCat.of L) ⟶ X) (s : Spec (CommRingCat.of L)) :
      (q s ∈ V (h - 1) ↔ F _ q = 1) ∧ (q s ∈ V (h + 1) ↔ F _ q = -1) := by
    have eq := hn (Spec.preimage (q ≫ X.isoSpec.hom)) X.isoSpec.inv
    rw [Spec.map_preimage, Category.assoc, Iso.hom_inv_id, Category.comp_id] at eq
    constructor
    · change (q ≫ X.isoSpec.hom) s ∈ PrimeSpectrum.zeroLocus {h - 1} ↔ _
      rw [zeroLocus_spec, map_sub, map_one, sub_eq_zero, eq]
    · change (q ≫ X.isoSpec.hom) s ∈ PrimeSpectrum.zeroLocus {h + 1} ↔ _
      rw [zeroLocus_spec, map_add, map_one, eq_neg_iff_add_eq_zero, eq]
  have co : (V (h - 1))ᶜ = V (h + 1) := by
    ext x
    have hh := he _ (X.fromSpecResidueField x) (⊥ : PrimeSpectrum (X.residueField x))
    erw [Scheme.fromSpecResidueField_apply (X := X) x] at hh
    rw [Set.mem_compl_iff, hh.1, hh.2]
    obtain ⟨h1, h2⟩ := hs _ (X.fromSpecResidueField x)
    refine ⟨fun hn1 => (sq_eq_one_iff.mp h1).resolve_left hn1, fun hm hp => h2 ?_⟩
    rw [← one_add_one_eq_two, ← eq_neg_iff_add_eq_zero]
    exact hp.symm.trans hm
  have hcl : IsClopen (V (h - 1)) := ⟨cl _, isClosed_compl_iff.mp (co.symm ▸ cl (h + 1))⟩
  have hcen (y : Y) : f y ∈ V (h - 1) := by
    have hy := (he _ (Y.fromSpecResidueField y ≫ f) (⊥ : PrimeSpectrum (Y.residueField y))).1.mpr
      (hc _ (Y.fromSpecResidueField y))
    erw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply (X := Y) y] at hy
    exact hy
  exact (he K a (⊥ : PrimeSpectrum K)).1.mp (all_of_surjective_components f hf hcl hcen _)

section Fibre
variable {R K : Type u} [CommRing R] [CommRing K] {H : GroupScheme (Spec (CommRingCat.of R))}
  {A B : CommRingCat.{u}} (c : R →+* K)
local notation "aK" => Spec.map (CommRingCat.ofHom c)
local notation "XK" => pullback H.X.hom aK

private def fibreScalar (q : Spec A ⟶ XK) : K →+* A :=
  (Spec.preimage (q ≫ pullback.snd _ _)).hom

private abbrev fibreTest (q : Spec A ⟶ XK) : CommAlgCat.{u} (CommRingCat.of R) :=
  letI := ((fibreScalar c q).comp c).toAlgebra
  CommAlgCat.of R A

private def fibreSection (q : Spec A ⟶ XK) : affinePoints H (fibreTest c q) :=
  Over.homMk (q ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    change _ = Spec.map (CommRingCat.ofHom ((fibreScalar c q).comp c))
    change _ = Spec.map (CommRingCat.ofHom c ≫ Spec.preimage (q ≫ pullback.snd _ _))
    rw [Spec.map_comp, Spec.map_preimage])

private theorem fibreScalar_map (q : Spec A ⟶ XK) (u : A ⟶ B) :
    fibreScalar c (Spec.map u ≫ q) = u.hom.comp (fibreScalar c q) := by
  suffices Spec.preimage ((Spec.map u ≫ q) ≫ pullback.snd _ _) =
      Spec.preimage (q ≫ pullback.snd _ _) ≫ u from congrArg CommRingCat.Hom.hom this
  apply Spec.map_injective
  rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, Category.assoc]

private def fibreMap (q : Spec A ⟶ XK) (u : A ⟶ B) :
    fibreTest c q ⟶ fibreTest c (Spec.map u ≫ q) := by
  let := ((fibreScalar c q).comp c).toAlgebra
  let := ((fibreScalar c (Spec.map u ≫ q)).comp c).toAlgebra
  exact CommAlgCat.ofHom (show A →ₐ[R] B from { u.hom with commutes' := fun r =>
    (DFunLike.congr_fun (fibreScalar_map c q u) (c r)).symm })

private theorem fibreSection_map (q : Spec A ⟶ XK) (u : A ⟶ B) :
    affinePointMap H (fibreMap c q u) (fibreSection c q) = fibreSection c (Spec.map u ≫ q) := by
  apply Over.OverMorphism.ext
  exact (Category.assoc (Spec.map u) q (pullback.fst _ _)).symm

end Fibre

section Root
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
  {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
  {j : affinePointFunctor (regularCentralizer b ε) ⟶ fixed k p.rootDatum}
  {K : Type u} [Field K] [Algebra k K] {A B : CommRingCat.{u}}

local notation "S" => toralAlgebra k (characterLattice p.torus)
local notation "C" => toralInvariants k p.rootDatum
local notation "J" => regularCentralizer b ε
local notation "φ" => regularCentralizerInclusion b ε
local notation "πG" => pullback.fst G.X.hom (algebraBaseMap k C)
variable (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] K)
private abbrev toralScalar : C →+* K := (x.comp (C).val).toRingHom
local notation "cK" => toralScalar (p := p) x
local notation "sK" => Spec.map (CommRingCat.ofHom cK)
private abbrev centralizerFibre := pullback (J).X.hom sK
local notation "Jx" => centralizerFibre (b := b) (ε := ε) x

private abbrev toralLift (l : K →+* A) :
    letI := (l.comp (algebraMap k K)).toAlgebra
    S →ₐ[k] A :=
  letI := (l.comp (algebraMap k K)).toAlgebra
  { l.comp x.toRingHom with commutes' := fun d => congrArg (fun r => l r) (x.commutes d) }

private def fibreRoot (j : affinePointFunctor J ⟶ fixed k p.rootDatum)
    (i : p.rootIndex) (A : CommRingCat.{u}) (q : Spec A ⟶ Jx) : A :=
  letI := ((fibreScalar cK q).comp (algebraMap k K)).toAlgebra
  evaluation p.rootDatum (toralLift x (fibreScalar cK q))
    ((j.app _ (fibreSection cK q)).val (.ofAdd (p.rootDatum.root i)))

private theorem fibreRoot_sq (hg : GoodCharacteristic k p.base)
    (j : affinePointFunctor J ⟶ fixed k p.rootDatum)
    (i : p.rootIndex) (hi : x (toralLinear k (p.rootDatum.root i)) = 0)
    (L : Type u) [Field L] (q : Spec (CommRingCat.of L) ⟶ Jx) :
    (fibreRoot x j i _ q : L) ^ 2 = 1 ∧ (2 : L) ≠ 0 := by
  let l := fibreScalar cK q
  let := (l.comp (algebraMap k K)).toAlgebra
  let y := toralLift x l
  have hv : ReflectionFixed (evaluation p.rootDatum y) i := by
    apply reflectionFixed_of_vanish
    let := (y.comp (C).val).toRingHom.toAlgebra
    change evaluation p.rootDatum y (toralLinear k (p.rootDatum.root i) ⊗ₜ[C] (1 : L)) = 0
    rw [evaluation_tmul, mul_one]
    exact (congrArg l hi).trans (map_zero l)
  refine ⟨rootValue_sq (j.app _ (fibreSection cK q)) hv, ?_⟩
  simpa only [map_ofNat, map_zero] using (algebraMap k L).injective.ne (hg.two_ne_zero i)

private theorem fibreRoot_eval (j : affinePointFunctor J ⟶ fixed k p.rootDatum)
    (i : p.rootIndex) (q : Spec A ⟶ Jx) {D : Test k p.rootDatum} (a : affinePoints J D)
    (f : D ⟶ fibreTest cK q) (hf : affinePointMap J f a = fibreSection cK q)
    (e : coverRing k p.rootDatum D →+* A)
    (he : ∀ (s : S) (d : D), e (s ⊗ₜ[C] d) = fibreScalar cK q (x s) * f.hom d) :
    fibreRoot x j i A q = e ((j.app D a).val (.ofAdd (p.rootDatum.root i))) := by
  let l := fibreScalar cK q
  let := (l.comp (algebraMap k K)).toAlgebra
  let y := toralLift x l
  have h := comparison_evaluation j a y f e he (p.rootDatum.root i)
  rw [hf] at h
  exact h.symm

private theorem fibreRoot_natural (j : affinePointFunctor J ⟶ fixed k p.rootDatum)
    (i : p.rootIndex) (u : A ⟶ B) (q : Spec A ⟶ Jx) :
    fibreRoot x j i _ (Spec.map u ≫ q) = u.hom (fibreRoot x j i _ q) := by
  let l := fibreScalar cK q
  let := (l.comp (algebraMap k K)).toAlgebra
  let y := toralLift x l
  refine fibreRoot_eval x j i _ _ (fibreMap cK q u) (fibreSection_map cK q u)
    (u.hom.comp (evaluation p.rootDatum y)) ?_
  intro s d
  rw [RingHom.comp_apply, fibreScalar_map, RingHom.comp_apply]
  have h := congrArg u.hom (evaluation_tmul p.rootDatum y s d)
  rw [map_mul] at h
  exact h

private theorem affine_fibre : IsAffine (Jx) := by
  have : IsSeparated (Lie.vectorScheme G).hom := by
    unfold Lie.vectorScheme
    infer_instance
  have hi : IsClosedImmersion (φ).hom.hom.left := isClosedSubgroup_fibreInclusion b ε
  have hj : IsAffineHom (J).X.hom := by
    rw [← (φ).hom.hom.w]
    change IsAffineHom (_ ≫ pullback.snd G.X.hom (algebraBaseMap k C))
    infer_instance
  exact isAffine_of_isAffineHom (pullback.snd (J).X.hom sK)

private theorem baseChange_fst {U V : Scheme.{u}} {H H' : GroupScheme U} (f : H ⟶ H') (s : V ⟶ U) :
    ((GroupScheme.baseChange s).map f).hom.hom.left ≫ pullback.fst H'.X.hom s =
      pullback.fst H.X.hom s ≫ f.hom.hom.left := by
  exact pullback.lift_fst _ _ _

private theorem central_projection {Z : GroupScheme (Spec (CommRingCat.of k))}
    {z : Z ⟶ G} (hz : IsSchemeTheoreticCenter z)
    {L : Type u} [CommRing L] [Algebra k L] [Algebra C L] [IsScalarTower k C L]
    (a : affinePoints J (CommAlgCat.of C L)) (w : Spec (CommRingCat.of L) ⟶ Z.X.left)
    (hw : (a ≫ (φ).hom.hom).left ≫ πG = w ≫ z.hom.hom.left) :
    ∃ g : Lie.AffinePoints G L, g ∈ (center G).carrier _ ∧
      (a ≫ (φ).hom.hom).left ≫ πG = g.left := by
  let g := Lie.affineBaseChangeEquiv k C G L (a ≫ (φ).hom.hom)
  have hg : g.left = (a ≫ (φ).hom.hom).left ≫ πG :=
    Lie.affineBaseChangeEquiv_left k C G L _
  let u : Lie.AffinePoints Z L := Over.homMk w (by
    rw [← z.hom.hom.w, ← Category.assoc, ← hw, ← hg]
    exact g.w)
  have he : g = u ≫ z.hom.hom := Over.OverMorphism.ext (hg.trans hw)
  exact ⟨g, he.symm ▸ hz.isCentral _ u, hg.symm⟩

local notation "BC" => GroupScheme.baseChange (algebraBaseMap k C)
private theorem central_projection_fibre {Z : GroupScheme (Spec (CommRingCat.of k))}
    {z : Z ⟶ G} (f : (BC).obj Z ⟶ J) (hf : f ≫ φ = (BC).map z)
    (r : Spec A ⟶ ((GroupScheme.baseChange sK).obj ((BC).obj Z)).X.left) :
    ∃ w : Spec A ⟶ Z.X.left,
      (fibreSection cK (r ≫ ((GroupScheme.baseChange sK).map f).hom.hom.left) ≫
        (φ).hom.hom).left ≫ πG = w ≫ z.hom.hom.left := by
  refine ⟨r ≫ pullback.fst ((BC).obj Z).X.hom sK ≫ pullback.fst Z.X.hom (algebraBaseMap k C), ?_⟩
  change ((r ≫ ((GroupScheme.baseChange sK).map f).hom.hom.left) ≫ pullback.fst (J).X.hom sK) ≫
    (φ).hom.hom.left ≫ πG = _
  rw [Category.assoc r, baseChange_fst, Category.assoc, Category.assoc, Category.assoc r,
    Category.assoc, ← Category.assoc f.hom.hom.left]
  change _ ≫ _ ≫ (f ≫ φ).hom.hom.left ≫ πG = _
  rw [hf, baseChange_fst]

private theorem fibreRoot_at_point (j : affinePointFunctor J ⟶ fixed k p.rootDatum)
    (i : p.rootIndex) {D : Test k p.rootDatum} (a : affinePoints J D)
    (e : coverRing k p.rootDatum D →+* K) (hx : ∀ s, toralPoint e s = x s) :
    ∃ q : Spec (CommRingCat.of K) ⟶ Jx, fibreRoot x j i _ q = rootValue e i (j.app D a) := by
  let := (cK).toAlgebra
  let l := e.comp (Algebra.TensorProduct.includeRight : D →ₐ[C] S ⊗[C] D).toRingHom
  have hl : ∀ c : C, l (algebraMap C D c) = x c.val :=
    fun c => (toralPoint_base e c).symm.trans (hx c.val)
  let v : D →ₐ[C] K := { l with commutes' := hl }
  let f : D ⟶ testAt p.rootDatum x := CommAlgCat.ofHom v
  let a' := affinePointMap J f a
  let q : Spec (CommRingCat.of K) ⟶ Jx := pullback.lift a'.left (𝟙 _) (by
    rw [Category.id_comp]
    exact a'.w)
  have hq : fibreScalar cK q = RingHom.id K := by
    suffices Spec.preimage (q ≫ pullback.snd _ _) = 𝟙 _ from congrArg CommRingCat.Hom.hom this
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_id]
    exact pullback.lift_snd _ _ _
  let g : D ⟶ fibreTest cK q := by
    let : Algebra C K := ((fibreScalar cK q).comp cK).toAlgebra
    have hlg (c : C) : l (algebraMap C D c) = fibreScalar cK q (x c.val) := by
      rw [hq, hl, RingHom.id_apply]
    exact CommAlgCat.ofHom (show D →ₐ[C] K from { l with commutes' := hlg })
  refine ⟨q, fibreRoot_eval x j i q a g ?_ e ?_⟩
  · apply Over.OverMorphism.ext
    exact (show q ≫ pullback.fst _ _ = a'.left from pullback.lift_fst _ _ _).symm
  · intro s d
    rw [hq, RingHom.id_apply, ← hx]
    change e (s ⊗ₜ[C] d) = e (s ⊗ₜ[C] (1 : D)) * e ((1 : S) ⊗ₜ[C] d)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem fibreRoot_center (hj : IsComparison p b ε j)
    (hg : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε) (i : p.rootIndex)
    {Z : GroupScheme (Spec (CommRingCat.of k))} {z : Z ⟶ G} (hz : IsSchemeTheoreticCenter z)
    (f : (BC).obj Z ⟶ J) (hf : f ≫ φ = (BC).map z)
    (L : Type u) [Field L]
    (r : Spec (CommRingCat.of L) ⟶ ((GroupScheme.baseChange sK).obj ((BC).obj Z)).X.left) :
    fibreRoot x j i _ (r ≫ ((GroupScheme.baseChange sK).map f).hom.hom.left) = 1 := by
  let q : Spec (CommRingCat.of L) ⟶ Jx := r ≫ ((GroupScheme.baseChange sK).map f).hom.hom.left
  let l := fibreScalar cK q
  let : Algebra k L := (l.comp (algebraMap k K)).toAlgebra
  let : Algebra C L := (l.comp cK).toAlgebra
  have : IsScalarTower k C L := IsScalarTower.of_algebraMap_eq fun d =>
    (congrArg l ((x.comp (C).val).commutes d)).symm
  obtain ⟨w, hw⟩ := central_projection_fibre x f hf r
  obtain ⟨g, hgc, hga⟩ := central_projection (L := L) hz (fibreSection cK q) w hw
  obtain ⟨_, _, _, hr⟩ := hj.center_root hg hb hχ hε (fibreSection cK q) g hgc hga
  change evaluation p.rootDatum (toralLift x l)
    ((j.app _ (fibreSection cK q)).val (.ofAdd (p.rootDatum.root i))) = 1
  rw [hr i, Units.val_one, map_one]

private theorem fibreRoot_one [IsAlgClosed K] (hj : IsComparison p b ε j)
    (hcomp : KostantCentralizerComponentsStatement.{u})
    (hg : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (i : p.rootIndex) (hi : x (toralLinear k (p.rootDatum.root i)) = 0)
    (q : Spec (CommRingCat.of K) ⟶ Jx) : fibreRoot x j i _ q = 1 := by
  obtain ⟨Z, z, hz⟩ := schemeTheoreticCenterExistence k G p.isConnectedReductive
  obtain ⟨hker, h⟩ := hcomp p hg b hb χ hχ ε hε
  let f := centerToRegularCentralizer b ε z hz hker
  have hf : f ≫ φ = (BC).map z := (h z hz).1
  have hsurj := ((h z hz).2.2 K (toralBasePoints k p.rootDatum K (x.comp (C).val))).2.1
  have := affine_fibre (b := b) (ε := ε) x
  exact sign_on_components (X := Jx) ((GroupScheme.baseChange sK).map f).hom.hom.left hsurj
    (fibreRoot x j i) (fibreRoot_natural x j i) (fibreRoot_sq x hg j i hi)
    (fibreRoot_center x hj hg hb hχ hε i hz f hf) K q

/-- Component surjectivity of the centre on Kostant fibres implies all geometric
root conditions for a normalized comparison, over every affine test algebra. -/
theorem IsComparison.mem_rootPoints_of_components (hj : IsComparison p b ε j)
    (hcomp : KostantCentralizerComponentsStatement.{u})
    (hg : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (D : Test k p.rootDatum) (a : affinePoints J D) : j.app D a ∈ rootPoints k p.rootDatum D := by
  intro L _ _ e i hi
  let : Algebra k L := ((toralPoint e).comp (algebraMap k S)).toAlgebra
  let y : S →ₐ[k] L := { toralPoint e with commutes' := fun _ => rfl }
  obtain ⟨q, hq⟩ := fibreRoot_at_point y j i a e (fun _ => rfl)
  exact hq.symm.trans (fibreRoot_one y hj hcomp hg hb hχ hε i (hi.vanish hg) q)

/-- The normalized comparison with codomain restricted to the root subgroup,
using the component theorem for the regular centralizer. -/
def IsComparison.toRootFunctor (hj : IsComparison p b ε j)
    (hcomp : KostantCentralizerComponentsStatement.{u})
    (hg : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε) :
    affinePointFunctor J ⟶ rootFunctor k p.rootDatum :=
  factor j (hj.mem_rootPoints_of_components hcomp hg hb hχ hε)

@[simp] theorem IsComparison.toRootFunctor_inclusion (hj : IsComparison p b ε j)
    (hcomp : KostantCentralizerComponentsStatement.{u})
    (hg : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε) :
    hj.toRootFunctor hcomp hg hb hχ hε ≫ inclusion k p.rootDatum = j :=
  factor_inclusion j _

end Root

end Langlands.Ngo.Cameral
