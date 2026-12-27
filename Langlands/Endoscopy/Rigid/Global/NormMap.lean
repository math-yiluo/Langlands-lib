import Langlands.Endoscopy.Rigid.Global.NormLimit

/-! # Functoriality of global norm-zero classes -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois CocharacterData Finsupp

universe u t t' t''

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))

namespace CocharacterData.Hom

local notation "Γ" => Gal(AlgebraicClosure F/F)

variable {Y : Type t} [AddCommGroup Y] {Y' : Type t'} [AddCommGroup Y']
  {Y'' : Type t''} [AddCommGroup Y'']
  {C : CocharacterData Gal(AlgebraicClosure F/F) Y}
  {D : CocharacterData Gal(AlgebraicClosure F/F) Y'}
  {E : CocharacterData Gal(AlgebraicClosure F/F) Y''}
  (f : C.Hom D) (g : D.Hom E) {i : Index F}

theorem divisors_translate (σ : Γ) (d : i.PlacesAbove ι →₀ Y) :
    f.divisors _ (C.translate σ d) = D.translate σ (f.divisors _ d) := by
  have he : ∑ x ∈ d.support, single x (d x) = d := d.sum_single
  rw [← he, map_sum, map_sum, map_sum, map_sum]
  simp only [translate_single, divisors_single, f.comm]

theorem divisors_norm (d : i.PlacesAbove ι →₀ Y) :
    f.divisors _ (Index.divisorNorm ι i C d) = Index.divisorNorm ι i D (f.divisors _ d) := by
  rw [Index.divisorNorm_apply, Index.divisorNorm_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ => f.divisors_translate ι _ d

theorem mapPlus_norm (hi : i.Splits C) (hj : i.Splits D)
    (x : C.plus (i.placeSystem ι).chosen) :
    Index.classNorm ι hj (f.mapPlus (i.placeSystem ι).chosen x) =
      f.divisors _ (Index.classNorm ι hi x) := by
  rcases x with ⟨_, d, hd, rfl⟩
  exact (f.divisors_norm ι d).symm

theorem mapPlus_toAbsolute (hi : i.Splits C) (hj : i.Splits D)
    (x : C.plus (i.placeSystem ι).chosen) :
    f.mapPlus (absoluteSystem ι).chosen (Index.toAbsolute ι hi x) =
      Index.toAbsolute ι hj (f.mapPlus (i.placeSystem ι).chosen x) := by
  rcases x with ⟨_, d, hd, rfl⟩
  apply Subtype.ext
  let s := (i.placeSystem ι).lift (absoluteSystem ι) Subtype.val
  change (D.relations _).mkQ (f.divisors _ (lmapDomain Y ℤ s d)) =
    (D.relations _).mkQ (lmapDomain Y' ℤ s (f.divisors _ d))
  have he : ∑ x ∈ d.support, single x (d x) = d := d.sum_single
  rw [← he, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  simp only [lmapDomain_apply, mapDomain_single, divisors_single]

variable (hc : ∃ i : Index F, i.Splits C) (hd : ∃ i : Index F, i.Splits D)
  (he : ∃ i : Index F, i.Splits E)

theorem mapPlus_mem_norm {x : C.plus (absoluteSystem ι).chosen} (hx : x ∈ globalNorm ι hc) :
    f.mapPlus (absoluteSystem ι).chosen x ∈ globalNorm ι hd := by
  obtain ⟨i, hi, hx⟩ := hx
  obtain ⟨j, hj⟩ := hd
  obtain ⟨k, hik, hjk⟩ := Index.common i j
  obtain ⟨y, hy, rfl⟩ := Index.normImage_mono ι hi hik hx
  refine ⟨k, hj.mono hjk, _, ?_, (f.mapPlus_toAbsolute ι (hi.mono hik) (hj.mono hjk) y).symm⟩
  apply LinearMap.mem_ker.mpr
  have hz : Index.classNorm ι (hi.mono hik) y = 0 := hy
  rw [f.mapPlus_norm ι (hi.mono hik), hz, map_zero]

/-- Map of the unions of finite norm kernels. -/
def mapNorm : globalNorm ι hc →ₗ[ℤ] globalNorm ι hd :=
  (f.mapPlus (absoluteSystem ι).chosen).restrict fun _ => f.mapPlus_mem_norm ι hc hd

theorem mapNorm_comp :
    (g.comp f).mapNorm ι hc he = (g.mapNorm ι hd he).comp (f.mapNorm ι hc hd) := by
  apply LinearMap.ext
  rintro ⟨⟨_, d, hd', rfl⟩, hx⟩
  apply Subtype.ext
  apply Subtype.ext
  change (E.relations _).mkQ ((g.comp f).divisors _ d) =
    (E.relations _).mkQ (g.divisors _ (f.divisors _ d))
  rw [divisors, comp, mapRange.linearMap_comp]
  rfl

theorem mapNorm_id : (id C).mapNorm ι hc hc = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨⟨_, d, hd', rfl⟩, hx⟩
  apply Subtype.ext
  apply Subtype.ext
  change (C.relations _).mkQ ((id C).divisors _ d) = (C.relations _).mkQ d
  rw [divisors, id, mapRange.linearMap_id, LinearMap.id_apply]

end CocharacterData.Hom

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup

omit [NumberField F] in
private theorem hom_eq_of_lin {Y Y' : Type u} [AddCommGroup Y] [AddCommGroup Y']
    {C : CocharacterData Gal(AlgebraicClosure F/F) Y} {D : CocharacterData Gal(AlgebraicClosure F/F) Y'}
    {f g : C.Hom D} (h : f.lin = g.lin) : f = g := by
  cases f
  cases g
  congr

variable {X X' : ReductiveObject F} {T : TorusObject F}
  (hX : X.IsValid (AlgebraicClosure F)) (hX' : X'.IsValid (AlgebraicClosure F))

/-- A commuting square of reductive pairs acts on the global cocharacter groups. -/
def reductivePlusMap (f : X.G ⟶ X'.G) (b : X.Gbar ⟶ X'.Gbar) (sq : X.q ≫ b = f ≫ X'.q) :
    ReductivePlusTor ι hX →ₗ[ℤ] ReductivePlusTor ι hX' :=
  (reductiveCoefficientMap hX hX' f b sq).mapNorm ι
    (exists_reductive_splitting_index hX) (exists_reductive_splitting_index hX')

theorem reductivePlusMap_id :
    reductivePlusMap ι hX hX (𝟙 X.G) (𝟙 X.Gbar) (by simp) = LinearMap.id := by
  let a := chosenChoice F X.Gbar hX.reductive_bar
  have he := ((algebraicFundamentalGroupFunctor F (AlgebraicClosure F)).1
    X.Gbar hX.reductive_bar a a).trans
    ((algebraicFundamentalGroupComparison F (AlgebraicClosure F) X.Gbar hX.reductive_bar).2.1 a)
  have e : reductiveCoefficientMap hX hX (𝟙 X.G) (𝟙 X.Gbar) (by simp) =
      CocharacterData.Hom.id _ := hom_eq_of_lin he
  unfold reductivePlusMap
  rw [e, CocharacterData.Hom.mapNorm_id]

theorem reductivePlusMap_comp {X'' : ReductiveObject F} (hX'' : X''.IsValid (AlgebraicClosure F))
    (f : X.G ⟶ X'.G) (b : X.Gbar ⟶ X'.Gbar) (sq : X.q ≫ b = f ≫ X'.q)
    (g : X'.G ⟶ X''.G) (c : X'.Gbar ⟶ X''.Gbar) (sq' : X'.q ≫ c = g ≫ X''.q) :
    (reductivePlusMap ι hX' hX'' g c sq').comp (reductivePlusMap ι hX hX' f b sq) =
      reductivePlusMap ι hX hX'' (f ≫ g) (b ≫ c)
        (by rw [← Category.assoc, sq, Category.assoc, sq', Category.assoc]) := by
  have e : (reductiveCoefficientMap hX' hX'' g c sq').comp (reductiveCoefficientMap hX hX' f b sq) =
      reductiveCoefficientMap hX hX'' (f ≫ g) (b ≫ c)
        (by rw [← Category.assoc, sq, Category.assoc, sq', Category.assoc]) := by
    apply hom_eq_of_lin
    exact (algebraicFundamentalGroupFunctor F (AlgebraicClosure F)).2 _ _ _
      hX.reductive_bar hX'.reductive_bar hX''.reductive_bar _ _ _ b c
  unfold reductivePlusMap
  rw [← CocharacterData.Hom.mapNorm_comp, e]

/-- The map from the global torus model to the reductive model, along
a morphism of pairs. The tower witnesses the torus comparison. -/
def torusToReductivePlus {B : Tower F} (hB : B.Admissible ι)
    (hT : T.IsValid (AlgebraicClosure F)) (f : T.S.toGrp ⟶ X.G)
    (b : T.Sbar.toGrp ⟶ X.Gbar) (sq : CommGroupScheme.groupHom T.q ≫ b = f ≫ X.q) :
    TorusPlusTor ι T.q →ₗ[ℤ] ReductivePlusTor ι hX :=
  ((torusToReductiveCoefficients hX hT f b sq).mapNorm ι
    (exists_splitting_index T.q hT.isTorus_bar) (exists_reductive_splitting_index hX)).comp
      (Submodule.inclusion (torus_globalNorm_eq ι hB hT).ge)

theorem torusToReductivePlus_independent {B B' : Tower F} (hB : B.Admissible ι)
    (hB' : B'.Admissible ι) (hT : T.IsValid (AlgebraicClosure F)) (f : T.S.toGrp ⟶ X.G)
    (b : T.Sbar.toGrp ⟶ X.Gbar) (sq : CommGroupScheme.groupHom T.q ≫ b = f ≫ X.q) :
    torusToReductivePlus ι hX hB hT f b sq = torusToReductivePlus ι hX hB' hT f b sq := rfl

theorem reductiveToTor_map (f : X.G ⟶ X'.G) (b : X.Gbar ⟶ X'.Gbar) (sq : X.q ≫ b = f ≫ X'.q)
    (x : ReductivePlusTor ι hX) :
    reductiveToTor ι hX' (reductivePlusMap ι hX hX' f b sq x) =
      (reductiveCoefficientMap hX hX' f b sq).mapTor (absoluteSystem ι).chosen
        (reductiveToTor ι hX x) := rfl

theorem reductiveToTor_torus {B : Tower F} (hB : B.Admissible ι)
    (hT : T.IsValid (AlgebraicClosure F)) (f : T.S.toGrp ⟶ X.G)
    (b : T.Sbar.toGrp ⟶ X.Gbar) (sq : CommGroupScheme.groupHom T.q ≫ b = f ≫ X.q)
    (x : TorusPlusTor ι T.q) :
    reductiveToTor ι hX (torusToReductivePlus ι hX hB hT f b sq x) =
      (torusToReductiveCoefficients hX hT f b sq).mapTor (absoluteSystem ι).chosen x := rfl

end Langlands.Endoscopy.Rigid.Global
