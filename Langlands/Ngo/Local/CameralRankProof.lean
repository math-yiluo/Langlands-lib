import Langlands.Ngo.Local.CameralRank
import Langlands.Ngo.Local.CameralNormalization.Proof
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.CommutativeAlgebra.NormalizedCover.Proof
import Langlands.GroupScheme.FixedWeil.RankProof

/-! # The inertia conductor measures the drop in toric rank -/

set_option autoImplicit false

universe u v z

open Langlands.GroupScheme Langlands.CommutativeAlgebra

namespace Langlands.Ngo.Local

/-- The toric rank of the normalized fixed Weil group on the closed fibre
is the rank of the character lattice less the inertia conductor. -/
theorem cameralRank : CameralRankStatement.{u,v,z} := by
  intro K _ _ ι _ X Y _ _ _ _ _ _ P _ b hb a ha x hx h H _ d
  obtain ⟨hW, hu⟩ := weylOrderUnit K ι X Y P b hb
  let π := cameralMonodromy P x h
  have hπ : (Nat.card π.range : K) ≠ 0 :=
    ne_zero_of_dvd_ne_zero hu.ne_zero (Nat.cast_dvd_cast π.range.card_subgroup_dvd_card)
  obtain ⟨hfin, hfree, -, het, hbranch⟩ :=
    CameralNormalization.cameralNormalization K ι X Y P b hb a ha
  have : Module.Finite (PowerSeries K) (normalizedCameral a) :=
    (@NormalizedCover.normalization (PowerSeries K) (LaurentSeries K) (cameralAlgebra a)
      _ _ _ _ _ _ _ _ hfin hfree het).2.2.2.2.1
  let _ := discResidue K
  obtain ⟨r, s, -, -, hstab, horbit⟩ := hbranch x hx h
  have := isAffine_specialFibre H.toGrp
  have hrank := FixedWeil.rank (PowerSeries K) K (normalizedCameral a) X P.weylGroup
    (normalizedAction a) (characterAction P) π.range (s.comp r) hstab horbit
    (specialFibre H.toGrp) (specialPointsIso d)
  rw [hrank, add_comm, ← Nat.cast_add]
  exact congrArg Nat.cast (conductor_add_normRank K P π hπ)

end Langlands.Ngo.Local
