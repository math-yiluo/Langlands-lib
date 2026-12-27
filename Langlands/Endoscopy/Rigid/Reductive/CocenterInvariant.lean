import Langlands.Endoscopy.Rigid.Reductive.CocenterMaps
import Langlands.Endoscopy.Rigid.Reductive.CocenterLift
import Langlands.Endoscopy.Rigid.ReductiveQuotientProof

/-! # The invariant computed in the cocenter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Rigid.ReductiveObject

open GroupScheme GroupScheme.AlgebraicFundamentalGroup LocalDuality
open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {X Y X' Y' : ReductiveObject F} {W : UExtension F K}

namespace Cocenter

variable (C : Cocenter X) (D : Cocenter Y) (hX : X.IsValid K) (hY : Y.IsValid K)
  [CharZero F] [IsAlgClosed K] {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}

local notation "hC" => C.valid hX (quotient_zero hX.isFppfQuotient)
local notation "hD" => D.valid hY (quotient_zero hY.isFppfQuotient)

/-- The cocenter torus has the same reductive lattice, and the torus family
identifies that lattice with rigid cohomology of the torus pair. -/
def identification (i : TorusFamily W) : YbarPlusTorRed hX ≃ SchemeRigidH1 W (X.z ≫ C.f) :=
  let hB := C.fundamental_bar_bijective hX
  let e := Equiv.ofBijective (mapTor hX (hC).reductiveObject_valid C.f C.b C.sq hB.2)
    ⟨mapTor_injective hX (hC).reductiveObject_valid C.f C.b C.sq (C.fundamental_bijective hX).2 hB,
      mapTor_surjective hX (hC).reductiveObject_valid C.f C.b C.sq hB⟩
  (e.trans (hC).latticeEquiv.symm.toEquiv).trans (i C.torus hC)

/-- Read the lattice class of a rigid cocycle by mapping it to the cocenter. -/
def invariant (i : TorusFamily W) (x : SchemeRigidH1 W X.z) : YbarPlusTorRed hX :=
  (C.identification hX i).symm (schemeMap W X.z (X.z ≫ C.f) C.f (𝟙 _) (Category.id_comp _).symm x)

theorem invariant_eq_iff (i : TorusFamily W) (x y : SchemeRigidH1 W X.z) :
    C.invariant hX i x = C.invariant hX i y ↔
    schemeMap W X.z (X.z ≫ C.f) C.f (𝟙 _) (Category.id_comp _).symm x =
    schemeMap W X.z (X.z ≫ C.f) C.f (𝟙 _) (Category.id_comp _).symm y :=
  (C.identification hX i).symm.injective.eq_iff

theorem invariant_surjective (hinv : IsLocalInvariant F K inv) (hW : W.IsCanonical inv)
    (i : TorusFamily W) : Function.Surjective (C.invariant hX i) := by
  have := C.mono hX.mono (quotient_zero hX.isFppfQuotient)
  have hf := quotient_points (K := K) hX.reductive C.tor.isConnectedReductive_of_fieldSplitting C.hf
  exact (C.identification hX i).symm.surjective.comp
    (Reductive.cocenter_surjective hinv hW hX.reductive C.hd C.sc_source C.hf hf hX.central)

theorem map_invariant (i : TorusFamily W) (x : SchemeRigidH1 W X.z) :
    mapPlus hX (hC).reductiveObject_valid C.f C.b C.sq (C.invariant hX i x).val =
      ((hC).latticeEquiv ((i C.torus hC).symm
        (schemeMap W X.z C.torus.z C.f (𝟙 _) (Category.id_comp _).symm x))).val := by
  let e := Equiv.ofBijective
    (mapTor hX (hC).reductiveObject_valid C.f C.b C.sq (C.fundamental_bar_bijective hX).2)
    ⟨mapTor_injective hX (hC).reductiveObject_valid C.f C.b C.sq (C.fundamental_bijective hX).2 (C.fundamental_bar_bijective hX),
      mapTor_surjective hX (hC).reductiveObject_valid C.f C.b C.sq (C.fundamental_bar_bijective hX)⟩
  exact congrArg Subtype.val (e.apply_symm_apply ((hC).latticeEquiv ((i C.torus hC).symm
    (schemeMap W X.z C.torus.z C.f (𝟙 _) (Category.id_comp _).symm x))))

/-- Mapping a rigid class between reductive objects with cocenter models carries
its invariant to the image under the induced map of augmentation quotients. -/
theorem invariant_natural {i : TorusFamily W} (hi : IsKalethaTorusFamily inv W i)
    (f : X.G ⟶ Y.G) (b : X.Gbar ⟶ Y.Gbar) (g : X.Z ⟶ Y.Z)
    (hz : X.z ≫ f = g ≫ Y.z) (sq : X.q ≫ b = f ≫ Y.q) (x : SchemeRigidH1 W X.z) :
    mapPlus hX hY f b sq (C.invariant hX i x).val =
      (D.invariant hY i (schemeMap W X.z Y.z f g hz x)).val := by
  obtain ⟨a, e, ha, he, hz', sq'⟩ := C.exists_maps D f b g hz sq
  apply mapPlus_injective hY (hD).reductiveObject_valid D.f D.b D.sq
    (D.fundamental_bijective hY).2 (D.fundamental_bar_bijective hY).1
  have H := torus_read_natural hi hC hD a e g hz' sq'
    (schemeMap W X.z C.torus.z C.f (𝟙 _) (Category.id_comp _).symm x)
  rw [D.map_invariant]
  refine (mapPlus_square (hX := hX) (hY := hY) (hX' := (hC).reductiveObject_valid)
    (hY' := (hD).reductiveObject_valid) (ha := sq) (hb := D.sq) (hc := C.sq)
    (hd := congrArg CommGroupScheme.groupHom sq') he.symm _).trans ?_
  rw [C.map_invariant]
  refine H.trans ?_
  have E : schemeMap W C.torus.z D.torus.z (CommGroupScheme.groupHom a) g hz'
        (schemeMap W X.z C.torus.z C.f (𝟙 _) (Category.id_comp _).symm x) =
      schemeMap W Y.z D.torus.z D.f (𝟙 _) (Category.id_comp _).symm
        (schemeMap W X.z Y.z f g hz x) := schemeMap_square ha x
  exact congrArg (fun t => ((hD).latticeEquiv ((i D.torus hD).symm t)).val) E

end Cocenter

end Langlands.Endoscopy.Rigid.ReductiveObject
